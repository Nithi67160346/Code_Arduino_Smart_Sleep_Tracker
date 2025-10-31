/*
  ESP32 SleepCycle Tracker (Stabilized HR Variability) + HTTP POST
  METHOD A: Persist epoch_idx across reboots using NVS (Preferences)
  - epochIndex continues from last saved index (next_idx) even after reboot
  - Increments and persists ONLY after a successful POST (2xx)
*/

#include <Wire.h>
#include <MPU6050.h>
#include <math.h>
#include <WiFi.h>
#include <HTTPClient.h>
#include <WiFiClientSecure.h>
#include <Preferences.h>   // <<-- NEW (NVS)

Preferences prefs;         // <<-- NEW

// -------------------- WiFi / API --------------------
const char* WIFI_SSID = "NTHX_2.4G";
const char* WIFI_PASS = "UWE89789";
const char* API_URL   = "https://angsila.cs.buu.ac.th/~67160346/sleep_track/api/dbwrite.php";
const char* API_KEY   = "2a92418414318ba8ae818c3dc925fa99";
// ❌ ไม่ต้องส่ง DEVICE_ID ใน JSON แล้ว ให้ PHP map จาก api_key เอง

// -------------------- Pins & Serial --------------------
#define SDA_PIN       21
#define SCL_PIN       22
#define PULSE_PIN     34
#define SERIAL_BAUD   115200

// -------------------- Epoch / Sampling --------------------
const uint16_t PULSE_SAMPLE_HZ  = 200;
const uint16_t MOTION_SAMPLE_HZ = 50;
const uint16_t EPOCH_SECONDS    = 30;
const uint32_t EPOCH_MS         = EPOCH_SECONDS * 1000UL;

// -------------------- Pulse Detection --------------------
const uint8_t  PULSE_OVERSAMPLE   = 6;
const uint16_t MA_WIN             = 8;
const int      PEAK_DIFF_MIN_MS   = 400;   // <= 150 BPM
const int      PEAK_DIFF_MAX_MS   = 1500;  // >= 40 BPM
const int      BPM_MIN_ACCEPT     = 40;
const int      BPM_MAX_ACCEPT     = 140;
const float    DC_ALPHA           = 0.0025f;
const int      THRESH_INIT        = 12;
const float    HYST_FALL_RATIO    = 0.6f;

// --- Beat gating (new) ---
const uint8_t  IBI_MED_WIN        = 5;       // rolling median window
const float    IBI_GATE_PCT       = 0.20f;   // ±20%

// -------------------- Motion (MPU6050) --------------------
const float    ACC_SENS           = 16384.0f;
const uint16_t MOTION_SMA_WIN     = 25;
const float    G0_ALPHA_SLOW      = 0.0015f;
const float    DELTA_LOW_G        = 0.010f;
const float    DELTA_AWAKE_G      = 0.060f;

// -------------------- Sleep Stages --------------------
enum SleepStage { STG_AWAKE, STG_LIGHT, STG_DEEP, STG_REM };

struct EpochFeatures {
  float   avgBPM   = 0.0f;
  float   hrStd    = 0.0f;    // robust std of BPM after Hampel cleaning
  float   motionG0 = 0.0f;
  uint16_t beats   = 0;
  bool    signalOK = false;
};

struct HRStats {
  float   baseline   = 0.0f;
  bool    ready      = false;
  uint8_t validCount = 0;
};

// -------------------- Globals --------------------
MPU6050 mpu;
unsigned long lastPulseSampleMs  = 0;
unsigned long lastMotionSampleMs = 0;
unsigned long epochStartMs       = 0;

float g0EMA = 1.0f;

// Pulse detector state
float dcEMA = 0.0f;
int   acThresh = THRESH_INIT;
bool  waitingForFall = false;
unsigned long lastPeakMs = 0;

// Buffers per epoch
#define MAX_SAMPLES_PER_EPOCH  8000
float bpmBuffer[MAX_SAMPLES_PER_EPOCH];
float motionBuffer[MAX_SAMPLES_PER_EPOCH];
uint16_t bpmCount = 0;
uint16_t motionCount = 0;

// IBI buffers (for gating + RMSSD)
#define MAX_BEATS_PER_EPOCH 200
uint16_t ibiMsBuffer[MAX_BEATS_PER_EPOCH];  // inter-beat intervals in ms
uint16_t ibiCount = 0;

// Rolling median IBI state
uint16_t ibiRecent[IBI_MED_WIN]; // circular
uint8_t  ibiRecentN = 0;
uint8_t  ibiRecentIdx = 0;

float motionSMA = 0.0f;
float motionSMAQueue[MOTION_SMA_WIN];
uint8_t motionSMAIdx = 0;

HRStats hrstats;

// <<-- CHANGE: keep as 32-bit to be safe for long-running logs
uint32_t epochIndex = 0;

// -------------------- Helpers --------------------
static inline void mpuInit() { Wire.begin(SDA_PIN, SCL_PIN); mpu.initialize(); }
static inline void adcInit() { analogSetPinAttenuation(PULSE_PIN, ADC_11db); pinMode(PULSE_PIN, INPUT); }

void wifiEnsure() {
  if (WiFi.status() == WL_CONNECTED) return;
  WiFi.mode(WIFI_STA);
  WiFi.begin(WIFI_SSID, WIFI_PASS);
  Serial.print("WiFi connecting");
  unsigned long t0 = millis();
  while (WiFi.status() != WL_CONNECTED) {
    delay(400); Serial.print('.');
    if (millis() - t0 > 20000) break; // 20s timeout
  }
  Serial.println();
  if (WiFi.status() == WL_CONNECTED) {
    Serial.print("WiFi OK, IP: "); Serial.println(WiFi.localIP());
  } else {
    Serial.println("WiFi failed (will retry later)");
  }
}

int readADCOverSampled() {
  long sum = 0;
  for (uint8_t i = 0; i < PULSE_OVERSAMPLE; i++) sum += analogRead(PULSE_PIN);
  return (int)(sum / PULSE_OVERSAMPLE);
}

void addMotionSMA(float val) {
  motionSMA -= motionSMAQueue[motionSMAIdx];
  motionSMAQueue[motionSMAIdx] = val;
  motionSMA += val;
  motionSMAIdx = (motionSMAIdx + 1) % MOTION_SMA_WIN;
}
float getMotionSMAAvg() { return motionSMA / (float)MOTION_SMA_WIN; }

static int cmp_u16(const void* a, const void* b) {
  uint16_t x = *(const uint16_t*)a, y = *(const uint16_t*)b;
  return (x<y) ? -1 : (x>y);
}
uint16_t median_u16(uint16_t *arr, uint8_t n) {
  uint16_t tmp[IBI_MED_WIN];
  for (uint8_t i=0;i<n;i++) tmp[i]=arr[i];
  qsort(tmp, n, sizeof(uint16_t), cmp_u16);
  return (n%2) ? tmp[n/2] : ((uint32_t)tmp[n/2-1]+tmp[n/2])/2;
}

// -------------------- Peak detection (AC + hysteresis) --------------------
bool detectACPeakAndGetIBI(uint16_t &outIBI) {
  static int ma = 0;       // smoothed AC
  static int env = 0;      // envelope for adaptive threshold
  int raw = readADCOverSampled();

  // DC removal
  dcEMA = dcEMA + DC_ALPHA * ((float)raw - dcEMA);
  int ac = (int)((float)raw - dcEMA);

  // Light smoothing
  ma = ma + (ac - ma) / (int)MA_WIN;
  int acSm = ma;

  // Update envelope and threshold
  if (abs(acSm) > env) env = abs(acSm); else env = (int)(0.995f * env);
  acThresh = max(THRESH_INIT, (int)(0.25f * env));

  unsigned long now = millis();
  if (!waitingForFall) {
    if (acSm > acThresh) {
      unsigned long dt = now - lastPeakMs; // IBI candidate
      if (dt >= PEAK_DIFF_MIN_MS && dt <= PEAK_DIFF_MAX_MS) {
        lastPeakMs = now;
        waitingForFall = true;
        outIBI = (uint16_t)dt;
        return true;
      } else if (dt > PEAK_DIFF_MAX_MS) {
        lastPeakMs = now;
        waitingForFall = true;
      }
    }
  } else {
    if (acSm < (int)(HYST_FALL_RATIO * acThresh)) waitingForFall = false;
  }
  return false;
}

// --- Beat gating using rolling median IBI (±20%) ---
bool acceptBeatByMedianGate(uint16_t ibi_ms) {
  if (ibiRecentN < IBI_MED_WIN) {
    // Warm-up: accept, just fill buffer
    ibiRecent[ibiRecentIdx] = ibi_ms;
    ibiRecentIdx = (ibiRecentIdx + 1) % IBI_MED_WIN;
    ibiRecentN++;
    return true;
  }
  // Compute rolling median
  uint16_t tmp[IBI_MED_WIN];
  for (uint8_t i=0;i<IBI_MED_WIN;i++) tmp[i]=ibiRecent[i];
  uint16_t med = median_u16(tmp, IBI_MED_WIN);

  float lo = med * (1.0f - IBI_GATE_PCT);
  float hi = med * (1.0f + IBI_GATE_PCT);
  bool ok = (ibi_ms >= lo && ibi_ms <= hi);

  // Slide window
  ibiRecent[ibiRecentIdx] = ibi_ms;
  ibiRecentIdx = (ibiRecentIdx + 1) % IBI_MED_WIN;
  return ok;
}

// -------------------- Data collection --------------------
void collectPulse() {
  unsigned long now = millis();
  if (now - lastPulseSampleMs >= (1000UL / PULSE_SAMPLE_HZ)) {
    lastPulseSampleMs = now;

    uint16_t ibi_ms;
    if (detectACPeakAndGetIBI(ibi_ms)) {
      float bpm = 60000.0f / ibi_ms;
      if (bpm < BPM_MIN_ACCEPT || bpm > BPM_MAX_ACCEPT) {
        // reject outlier
      } else {
        if (acceptBeatByMedianGate(ibi_ms)) {
          if (ibiCount < MAX_BEATS_PER_EPOCH) ibiMsBuffer[ibiCount++] = ibi_ms;
          if (bpmCount < MAX_SAMPLES_PER_EPOCH) bpmBuffer[bpmCount++] = bpm;
        } else {
          // rejected by IBI median gate
        }
      }
    }
  }
}

void collectMotion() {
  unsigned long now = millis();
  if (now - lastMotionSampleMs >= (1000UL / MOTION_SAMPLE_HZ)) {
    lastMotionSampleMs = now;

    int16_t ax, ay, az, gx, gy, gz;
    mpu.getMotion6(&ax, &ay, &az, &gx, &gy, &gz);

    float axg = (float)ax / ACC_SENS;
    float ayg = (float)ay / ACC_SENS;
    float azg = (float)az / ACC_SENS;
    float mag = sqrtf(axg*axg + ayg*ayg + azg*azg);

    g0EMA = (1.0f - G0_ALPHA_SLOW) * g0EMA + G0_ALPHA_SLOW * mag;

    addMotionSMA(mag);
    float mAvg = getMotionSMAAvg();

    float excess = mAvg - g0EMA; if (excess < 0) excess = 0;
    if (motionCount < MAX_SAMPLES_PER_EPOCH) motionBuffer[motionCount++] = excess;
  }
}

// -------------------- Robust cleaning (Hampel) --------------------
uint16_t hampelClean(float *x, uint16_t n, uint8_t win, float k) {
  if (n == 0 || win < 3) return n;
  float tmp[11]; // supports win <= 11 (we use 5)
  uint16_t out = 0;
  for (uint16_t i=0;i<n;i++) {
    uint8_t w = 0;
    int16_t s = (int16_t)i - (win/2), e = (int16_t)i + (win/2);
    if (s < 0) s = 0; if (e >= (int16_t)n) e = n-1;
    for (int16_t j=s; j<=e && w<11; j++) tmp[w++] = x[j];

    for (uint8_t a=1;a<w;a++){
      float key=tmp[a]; int8_t b=a-1;
      while (b>=0 && tmp[b]>key){ tmp[b+1]=tmp[b]; b--; }
      tmp[b+1]=key;
    }
    float med = (w%2)? tmp[w/2] : (tmp[w/2-1]+tmp[w/2])/2.0f;

    float devs[11];
    for (uint8_t a=0;a<w;a++) devs[a]=fabsf(tmp[a]-med);
    for (uint8_t a=1;a<w;a++){
      float key=devs[a]; int8_t b=a-1;
      while (b>=0 && devs[b]>key){ devs[b+1]=devs[b]; b--; }
      devs[b+1]=key;
    }
    float mad = (w%2)? devs[w/2] : (devs[w/2-1]+devs[w/2])/2.0f;
    float thr = k * 1.4826f * (mad + 1e-6f);

    if (fabsf(x[i]-med) <= thr) x[out++] = x[i];
  }
  return out;
}

// -------------------- Features, Baseline, Classification --------------------
SleepStage classifyEpoch(const EpochFeatures& f); // forward

void resetEpochBuffers() { bpmCount = 0; motionCount = 0; ibiCount = 0; }

void updateHRBaseline(const EpochFeatures& f) {
  if (!f.signalOK) return;
  if (f.avgBPM < 40 || f.avgBPM > 110) return;
  hrstats.baseline = (hrstats.baseline * hrstats.validCount + f.avgBPM) / (float)(hrstats.validCount + 1);
  hrstats.validCount++;
  const uint8_t MIN_VALID_BASELINE_EPOCHS = 4;
  if (hrstats.validCount >= MIN_VALID_BASELINE_EPOCHS) hrstats.ready = true;
}

float computeRMSSDms(const uint16_t* ibi, uint16_t n) {
  if (n < 2) return 0.0f;
  double sumsq = 0.0;
  uint16_t pairs = 0;
  for (uint16_t i=1;i<n;i++){
    int32_t d = (int32_t)ibi[i] - (int32_t)ibi[i-1];
    sumsq += (double)d * (double)d;
    pairs++;
  }
  if (pairs==0) return 0.0f;
  return (float)sqrt(sumsq / pairs);
}

EpochFeatures computeEpochFeatures() {
  EpochFeatures f;

  // 1) Robust clean BPM via Hampel (win=5, k=3)
  uint16_t n = bpmCount;
  if (n > 0) {
    uint16_t nClean = hampelClean(bpmBuffer, n, 5, 3.0f);
    if (nClean > 0) {
      float sum = 0.0f;
      for (uint16_t i=0;i<nClean;i++) sum += bpmBuffer[i];
      f.avgBPM = sum / nClean;

      float ss = 0.0f;
      for (uint16_t i=0;i<nClean;i++) {
        float d = bpmBuffer[i] - f.avgBPM;
        ss += d*d;
      }
      f.hrStd = sqrtf(ss / nClean);
      f.beats = nClean;
    }
  }

  // 2) Motion avg
  if (motionCount > 0) {
    float sum = 0.0f;
    for (uint16_t i=0;i<motionCount;i++) sum += motionBuffer[i];
    f.motionG0 = sum / motionCount;
  }

  // 3) Signal quality (>=5 beats/epoch)
  f.signalOK = (f.beats >= 5);

  return f;
}

// Classification
SleepStage classifyEpoch(const EpochFeatures& f) {
  const float MOT_LOW   = DELTA_LOW_G;
  const float MOT_AWAKE = DELTA_AWAKE_G;

  float base = (hrstats.validCount > 0) ? hrstats.baseline
              : ((f.signalOK && f.avgBPM > 0) ? f.avgBPM : 65.0f);

  const float HR_HIGH   = base + 12.0f;
  const float HR_LOW    = base - 5.0f;
  const float HRV_HIGH  = 6.0f;

  if (f.motionG0 > MOT_AWAKE) return STG_AWAKE;

  if (f.motionG0 <= MOT_LOW) {
    if (!f.signalOK) return STG_LIGHT;
    if (f.avgBPM <= HR_LOW && f.hrStd < HRV_HIGH) return STG_DEEP;
    if (f.hrStd >= HRV_HIGH && f.avgBPM >= base + 1.0f) return STG_REM;
    return STG_LIGHT;
  }

  if (f.signalOK && f.avgBPM >= HR_HIGH) return STG_AWAKE;
  return STG_LIGHT;
}

const char* stageName(SleepStage s) {
  switch (s) { case STG_AWAKE: return "AWAKE"; case STG_LIGHT: return "LIGHT";
               case STG_DEEP:  return "DEEP";  case STG_REM:   return "REM"; }
  return "UNK";
}

void printEpochCSV(uint32_t idx, const EpochFeatures& f, SleepStage s) { // <<-- idx 32-bit
  unsigned long t = millis();
  Serial.print(idx);          Serial.print(',');
  Serial.print(t);            Serial.print(',');
  Serial.print(stageName(s)); Serial.print(',');
  Serial.print(f.avgBPM, 2);  Serial.print(',');
  Serial.print(f.hrStd, 2);   Serial.print(',');
  Serial.print(f.motionG0, 4);Serial.print(',');
  Serial.print(f.beats);      Serial.print(',');
  Serial.println(f.signalOK ? 1 : 0);
}

// -------------------- HTTP POST per epoch --------------------
bool postEpochToServer(uint32_t idx, const EpochFeatures& f, SleepStage s, unsigned long ts_ms) { // <<-- idx 32-bit
  wifiEnsure();
  if (WiFi.status() != WL_CONNECTED) {
    Serial.println("[POST] Skip (WiFi not connected)");
    return false;
  }

  WiFiClientSecure client;
  client.setInsecure(); // TODO: replace with client.setCACert(root_ca) for production

  HTTPClient http;
  if (!http.begin(client, API_URL)) {
    Serial.println("[POST] begin() failed");
    return false;
  }
  http.addHeader("Content-Type", "application/json");

  // Build JSON payload
  String json;
  json.reserve(320);
  json += "{";
  json += "\"api_key\":\"";      json += API_KEY;           json += "\",";
  json += "\"epoch_idx\":";      json += idx;               json += ",";
  json += "\"ts_ms\":";          json += (uint32_t)ts_ms;   json += ",";
  json += "\"stage\":\"";        json += stageName(s);      json += "\",";
  json += "\"avg_bpm\":";        json += String(f.avgBPM, 2);      json += ",";
  json += "\"hr_std\":";         json += String(f.hrStd, 2);       json += ",";
  json += "\"avg_motion_g0\":";  json += String(f.motionG0, 4);    json += ",";
  json += "\"beats\":";          json += f.beats;           json += ",";
  json += "\"signal_ok\":";      json += (f.signalOK ? 1 : 0);
  json += "}";

  int code = http.POST(json);
  Serial.printf("[POST] code=%d, json=%s\n", code, json.c_str());
  if (code > 0) {
    String resp = http.getString();
    Serial.printf("[POST] resp=%s\n", resp.c_str());
  }
  http.end();
  return (code >= 200 && code < 300);
}

// -------------------- Setup / Loop --------------------
void setup() {
  Serial.begin(SERIAL_BAUD);
  delay(300);
  Serial.println("Booting SleepCycle Tracker (Stabilized HRV + HTTP POST)...");
  WiFi.mode(WIFI_STA);

  // <<-- NEW: open NVS namespace and load next_idx
  prefs.begin("sleeptrk", false);
  uint32_t next_idx = prefs.getUInt("next_idx", 0);
  epochIndex = next_idx;
  Serial.print("[NVS] Start next_idx="); Serial.println(next_idx);

  wifiEnsure();

  for (uint8_t i=0;i<MOTION_SMA_WIN;i++) motionSMAQueue[i]=0.0f;

  adcInit();
  mpuInit();
  if (!mpu.testConnection()) Serial.println("MPU6050 connection FAILED");
  else                       Serial.println("MPU6050 connected");

  lastPulseSampleMs  = millis();
  lastMotionSampleMs = millis();
  epochStartMs       = millis();

  Serial.println("epoch_idx,ts_ms,stage,avg_bpm,hr_std,avg_motion_g0,beats,signal_ok");
}

void loop() {
  collectPulse();
  collectMotion();

  unsigned long now = millis();
  if (now - epochStartMs >= EPOCH_MS) {
    EpochFeatures f = computeEpochFeatures();
    updateHRBaseline(f);
    SleepStage s = classifyEpoch(f);

    // Print to Serial (CSV)
    printEpochCSV(epochIndex, f, s);

    // POST to server (ts_ms = now)
    bool ok = postEpochToServer(epochIndex, f, s, now);
    if (ok) {
      // ✅ Increase index ONLY after successful POST, then persist
      epochIndex++;
      prefs.putUInt("next_idx", epochIndex);
      // (ไม่ปิด prefs เพื่อเขียนซ้ำรอบหน้าได้ทันที; ถ้าต้องการปิดให้ใช้ prefs.end(); แล้วเปิดใหม่ก่อน put แต่ไม่จำเป็น)
      Serial.print("[NVS] Saved next_idx="); Serial.println(epochIndex);
    } else {
      Serial.println("[POST] failed; will retry same epoch_idx");
    }

    // Next epoch window
    epochStartMs = now;
    resetEpochBuffers();
  }
}
