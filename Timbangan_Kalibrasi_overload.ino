// ============================
// Library Yang Digunakan
// ============================

// Library Komunikasi Dasar
#include <Wire.h>
#include <SPI.h>
#include <Ticker.h>
#include <math.h>

// Library Perangkat Keras (Sensor & Modul)
#include <LiquidCrystal_I2C.h>  // LCD I2C
#include "HX711.h"              // Load Cell
#include <MFRC522.h>            // RFID

// Library Koneksi & Protokol Jaringan
#include <WiFi.h>               // WiFi
#include <HTTPClient.h>         // HTTP Requests
#include <ArduinoWebsockets.h>  // WebSocket
#include <NTPClient.h>      // <-- TAMBAHKAN INI UNTUK NTP
#include <WiFiUdp.h>        // <-- DAN INI UNTUK UDP (Dibutuhkan oleh NTPClient)

// Library Pemrosesan Data
#include <ArduinoJson.h>        // JSON Handling
#include <algorithm>            // Fungsi algoritma STL (misalnya std::sort)

// Library untuk Sensor DHT
#include <Adafruit_Sensor.h>      // Diperlukan untuk Adafruit Unified Sensor
#include <DHT.h>                  // Library DHT utama
#include <DHT_U.h>                // Diperlukan untuk Adafruit Unified Sensor

// ============================
// Inisialisasi Pin Perangkat Keras (Sensor & Modul)
// ============================

// Pin I2C untuk LCD
#define SDA_PIN 27          // Serial Data Line (SDA) untuk komunikasi I2C
#define SCL_PIN 26          // Serial Clock Line (SCL) untuk komunikasi I2C

// Pin untuk Load Cell (HX711)
const int LOADCELL_DOUT_PIN = 33;  // Data Output (DOUT) dari HX711
const int LOADCELL_SCK_PIN = 32;   // Serial Clock Input (SCK) untuk HX711

// Pin untuk RFID Reader (MFRC522)
#define RFID_SDA_PIN 21     // Slave Select (SDA/SS) pin untuk RFID
#define RFID_RST_PIN 22     // Reset pin untuk RFID

#define BUTTON_1 25
#define BUTTON_2 14
#define BUTTON_3 12
#define BUTTON_4 13
#define BUTTON_5 15

#define DHT_PIN 4
#define DHT_TYPE DHT22

#define BUZZER_PIN 16

// ============================
// Konfigurasi Jaringan WiFi
// ============================
// const char* WIFI_SSID = "ICT-LAB WORKSPACE";
// const char* WIFI_PASSWORD = "ICTLAB2024";
const char* WIFI_SSID = "Fathia";
const char* WIFI_PASSWORD = "Fam@12345";
const char* WIFI_SSID_2 = "Ariq";
const char* WIFI_PASSWORD_2 = "Abs@12345";


// ============================
// Konfigurasi Alamat Server Backend
// ============================
String HOST_URL = "http://ariqbs.my.id/api/";

// ============================
// Inisialisasi WebSocket
// ============================
using namespace websockets;
const char* websocket_server = "";   // Alamat WebSocket server
WebsocketsClient client;            // Objek WebSocket client untuk komunikasi

// ============================
// Inisialisasi Library Perangkat Keras
// ============================
HX711 scale;                         // Objek untuk Load Cell (HX711)
LiquidCrystal_I2C lcd(0x27, 16, 2);  // Inisialisasi LCD I2C dengan alamat 0x27, ukuran 16x2
MFRC522 mfrc522(RFID_SDA_PIN, RFID_RST_PIN);  // Inisialisasi RFID Reader
DHT_Unified dht(DHT_PIN, DHT_TYPE); // Objek DHT untuk membaca sensor

// --- utils: URL decode sederhana ---
String urlDecode(const String& s) {
  String r; r.reserve(s.length());
  for (size_t i = 0; i < s.length(); ++i) {
    char c = s[i];
    if (c == '+') { r += ' '; }
    else if (c == '%' && i + 2 < s.length()) {
      auto hex = [](char ch)->int {
        if (ch >= '0' && ch <= '9') return ch - '0';
        if (ch >= 'A' && ch <= 'F') return 10 + (ch - 'A');
        if (ch >= 'a' && ch <= 'f') return 10 + (ch - 'a');
        return 0;
      };
      char h1 = s[i+1], h2 = s[i+2];
      char dec = char((hex(h1) << 4) | hex(h2));
      r += dec; i += 2;
    } else { r += c; }
  }
  return r;
}

// --- utils: parse "MODE;;payload" ---
void parseModeAndText(const String& raw, String& outMode, String& outText) {
  outMode = raw; outText = "";
  int p = raw.indexOf(';');
  if (p < 0) return;                    // format lama: hanya mode
  outMode = raw.substring(0, p);
  String rest = raw.substring(p + 1);
  if (rest.startsWith(";")) rest = rest.substring(1);  // dukung ";;"
  outMode.trim(); rest.trim();
  if (rest.startsWith("url:")) {
    outText = urlDecode(rest.substring(4));
  } else {
    outText = rest;                     // fallback: plain text
  }
}

// ============================
// Variabel Global
// ============================

Ticker retryTimer;

static StaticJsonDocument<256> doc;
static StaticJsonDocument<256> dataDoc;
static StaticJsonDocument<512> doc512;
static StaticJsonDocument<1024> doc1024;

bool isWaitingForRFID = false;       // Status: Menunggu input dari RFID
bool rfidInputMode = false;          // Mode input RFID aktif atau tidak
bool isSubscribed = false;           // Status: Subscribe ke WebSocket atau Tidak
bool isGantiBotol = false;           // Status: Apakah botol baru atau tidak
bool temperatureDisplayMode = false; // Status: Apakah mode tampilan suhu/kelembaban aktif

String message = "";                 // Pesan yang akan dikirim
String lastCardUID = "";             // UID terakhir dari kartu RFID yang dipindai

int user_id = 0;                     // ID pengguna
float weight = 0.0;                  // Berat yang terukur dari Load Cell

// ==== Stabilizer & HOLD (tambahan) ====
float displayWeight_stab = 0.0;
bool  displayInit_stab   = false;
const int STAB_WIN = 10;
float stabRing[STAB_WIN];
int   stabIdx = 0;
bool  stabFilled = false;

const float ZERO_CLAMP_G     = 0.8f;   // di bawah ini dipaksa 0 g
const float STABLE_SPAN_G    = 0.4f;   // rentang max-min dianggap stabil
const float UPDATE_THRESH_G  = 0.5f;   // beda dari display untuk update nilai
const float RELEASE_EXTRA_G  = 1.0f;   // jika tidak stabil, update jika beda besar
const float RES_STEP_G       = 0.1f;

int retryCount = 0;                  // Jumlah Percobaan Koneksi ke WebSocket
const int maxRetries = 5;            // Batas maksimal percobaan ulang

float currentTemperature = 0.0;     // Variabel untuk menyimpan suhu
float currentHumidity = 0.0;        // Variabel untuk menyimpan kelembaban

// Tambahkan variabel global untuk tracking waktu pembacaan DHT
unsigned long lastDHTReadMillis = 0;
// DHT22 bisa dibaca setiap 0.5 detik, tapi untuk stabilitas bisa pakai 1-2 detik
const long DHT_READ_INTERVAL_MS = 1000; // Baca setiap 1 detik

// Variabel untuk menjadwalkan pengiriman data DHT ke API
unsigned long lastDHTApiSendMillis = 0;
// const long DHT_API_SEND_INTERVAL_MS = 3600000;

// Tambahkan variabel baru untuk menyimpan jam terakhir data DHT dikirim
int lastSentHour = -1; // Inisialisasi dengan -1 agar data terkirim di jam pertama kali perangkat hidup

// ============================
// Proteksi Overload Load Cell (> 5 kg)
// ============================
bool overloadMode = false;
const float CAPACITY_G        = 5000.0f;   // kapasitas nominal (5 kg)
const float CUTOFF_UP_G       = 5200.0f;   // ambang naik untuk trigger proteksi
const float CUTOFF_DOWN_G     = 4900.0f;   // ambang turun untuk melepas proteksi
const int   OVER_CONFIRM_N    = 10;        // konfirmasi N sampel berturut-turut saat naik
const int   SAFE_CONFIRM_N    = 10;        // konfirmasi N sampel berturut-turut saat turun
unsigned long lastOverChkMs   = 0;
const unsigned long OVERCHK_INTERVAL_MS = 200; // interval cek saat overload
int overConfirmCnt = 0;
int safeConfirmCnt = 0;


// Tambahan: Tambahkan variabel untuk menandai apakah sudah dikirim pada menit ini
bool sentThisMinute = false; // Ini akan menjadi flag baru

// Variabel global untuk menyimpan ID perangkat (MAC Address)
String deviceID; 

// NTP Client
WiFiUDP ntpUDP;
NTPClient timeClient(ntpUDP, "pool.ntp.org", 7 * 3600, 60000); // Server NTP, Offset Waktu (7 jam untuk WIB), Interval Update (60 detik)
// Ganti 7 * 3600 dengan offset WIB (Waktu Indonesia Barat) dalam detik
// 7 * 3600 = 25200

volatile bool wsConnected = false;
volatile bool wsReconnectScheduled = false;
unsigned long wsReconnectAt = 0;
uint32_t wsBackoffMs = 2000;       // mulai 2 detik, naik eksponensial hingga 60 detik
const uint32_t WS_BACKOFF_MAX = 60000;


void setup() {
  // ============================
  // Inisialisasi Serial Monitor
  // ============================
  Serial.begin(115200);

  // ============================
  // Inisialisasi I2C untuk LCD
  // ============================
  Wire.begin(SDA_PIN, SCL_PIN);  // Memulai komunikasi I2C dengan pin SDA dan SCL yang telah didefinisikan
  lcd.init();                    // Inisialisasi LCD
  lcd.backlight();               // Mengaktifkan backlight pada LCD agar layar terlihat terang

  // ============================
  // Inisialisasi Load Cell (HX711)
  // ============================
  scale.begin(LOADCELL_DOUT_PIN, LOADCELL_SCK_PIN);  // Menghubungkan Load Cell dengan pin DOUT dan SCK
  scale.set_scale(402.25);                            // Kalibrasi Load Cell dengan faktor skala (adjust sesuai kebutuhan)
  // Nilai 402.25 adalah faktor kalibrasi yang menentukan sensitivitas pengukuran berat

  // ============================
  // Inisialisasi RFID Reader (MFRC522)
  // ============================
  SPI.begin();             // Memulai komunikasi SPI (Serial Peripheral Interface)
  mfrc522.PCD_Init();      // Inisialisasi modul RFID MFRC522

  pinMode(BUTTON_1, INPUT_PULLUP);
  pinMode(BUTTON_2, INPUT_PULLUP);
  pinMode(BUTTON_3, INPUT_PULLUP);
  pinMode(BUTTON_4, INPUT_PULLUP);
  pinMode(BUTTON_5, INPUT_PULLUP);
  pinMode(BUZZER_PIN, OUTPUT);

  // ============================
  // Inisialisasi Sensor DHT
  // ============================
  dht.begin();
  sensor_t sensor;
  dht.temperature().getSensor(&sensor);
  // Serial.println(F("------------------------------------"));
  // Serial.println(F("Informasi Sensor DHT:"));
  // Serial.print(F("Tipe Sensor:   ")); Serial.println(sensor.name);
  // Serial.print(F("Versi:         ")); Serial.println(sensor.version);
  // Serial.print(F("ID Unik:       ")); Serial.println(sensor.sensor_id);
  // Serial.print(F("Delay Maks:    ")); Serial.print(sensor.max_value); Serial.println(F(" ms"));
  // Serial.print(F("Min Suhu:      ")); Serial.print(sensor.min_value); Serial.println(F(" *C"));
  // Serial.print(F("Max Suhu:      ")); Serial.print(sensor.max_value); Serial.println(F(" *C"));
  // dht.humidity().getSensor(&sensor);
  // Serial.print(F("Min Kelembaban:")); Serial.print(sensor.min_value); Serial.println(F(" %"));
  // Serial.print(F("Max Kelembaban:")); Serial.print(sensor.max_value); Serial.println(F(" %"));
  // Serial.println(F("------------------------------------"));

  // ============================
  // Koneksi ke Jaringan WiFi
  // ============================
  connectToWiFi();

  // ============================
  // Inisialisasi ID Perangkat (MAC Address)
  // ============================
  deviceID = WiFi.macAddress();
  Serial.print("Device ID (MAC Address): ");
  Serial.println(deviceID);

  // ============================
  // Inisialisasi NTP Client
  // ============================
  Serial.println("Memulai NTP Client...");
  timeClient.begin();
  timeClient.update();
  Serial.print("Waktu saat ini: ");
  Serial.println(timeClient.getFormattedTime());

  // ============================
  // Mengambil URL dari NGROK
  // ============================
  getNGROKUrl("get-ngrok");

  // ============================
  // Inisialisasi WebSocket untuk Komunikasi Real-Time
  // ============================
  client.onMessage(onMessageReceived);  // Menetapkan callback function untuk menangani pesan yang diterima dari WebSocket
  client.onEvent(onEvents);
  client.connect(websocket_server);     // Menghubungkan ke server WebSocket

  // ============================
  // Mulai retry timer untuk pengecekan pesan penting
  // ============================
  retryTimer.attach(10, checkSubscriptionStatus);
}

void loop() {

  // --- Proteksi OVERLOAD aktif: HX711 dimatikan, tampilkan peringatan, cek berkala untuk pulih ---
  if (overloadMode) {
    // Tampilkan warning di LCD
    lcd.setCursor(0, 0);
    lcd.print("OVERLOAD >5kg  ");
    lcd.setCursor(0, 1);
    lcd.print("Turunkan beban ");
    // Beep pendek tiap detik agar pengguna sadar
    static unsigned long lastBeep = 0;
    if (millis() - lastBeep > 1000) {
      tone(BUZZER_PIN, 1800, 80);
      lastBeep = millis();
    }

    // Cek berkala apakah sudah aman
    if (millis() - lastOverChkMs >= OVERCHK_INTERVAL_MS) {
      lastOverChkMs = millis();
      scale.power_up();
      delay(10); // beri waktu bangun
      float w_check = scale.get_units(3); // baca cepat
      scale.power_down();
      if (w_check < CUTOFF_DOWN_G) {
        safeConfirmCnt++;
        if (safeConfirmCnt >= SAFE_CONFIRM_N) {
          // Kembali normal
          overloadMode = false;
          safeConfirmCnt = 0;
          overConfirmCnt = 0;
          scale.power_up();
          lcdTwoLine("Overload aman", "Kembali normal");
          delay(600);
        }
      } else {
        safeConfirmCnt = 0;
      }
    }
    // Skip seluruh proses normal saat overload
    delay(50);
    return;
  }

  // ============================
  // Memproses ketika button diklik
  // ============================
  if (digitalRead(BUTTON_1) == LOW) {
    tareScale();
    lcd.clear();
    lcd.setCursor(0, 0);
    if(isGantiBotol){
      lcd.print("Timbang Botol");
    } else {
      lcd.print("Berat:");
    }
    rfidInputMode = false;
    temperatureDisplayMode = false;
  }
  if (digitalRead(BUTTON_2) == LOW) {
    lcdFull("Mode:", "Ganti Botol");
    delay(2000);
    lcd.clear();
    lcd.setCursor(0, 0);
    lcd.print("Timbang Botol");
    isGantiBotol = true;
    rfidInputMode = false;
    temperatureDisplayMode = false;
  }
  if (digitalRead(BUTTON_3) == LOW) {
    Serial.println("Mode Timbang");
    lcdFull("Mode:", "Timbangan");
    delay(2000);
    lcd.clear();
    lcd.setCursor(0, 0);
    lcd.print("Berat:");
    isGantiBotol = false;
    rfidInputMode = false;
    temperatureDisplayMode = false;
    if(!isSubscribed){
      getNGROKUrl("get-ngrok");
    }
  }
  if (digitalRead(BUTTON_4) == LOW) {
    Serial.println("Mode RFID");
    lcdFull("Mode:", "Update RFID");
    delay(2000);
    isGantiBotol = false;
    rfidInputMode = true;
    temperatureDisplayMode = false;
    if(!isSubscribed){
      getNGROKUrl("get-ngrok");
    }
  }
  if (digitalRead(BUTTON_5) == LOW) {
    Serial.println("Mode Suhu/Kelembaban");
    lcdFull("Mode:", "Suhu & Lembab");
    delay(2000);
    // Masuk ke mode tampilan suhu/kelembaban
    temperatureDisplayMode = true;
    isGantiBotol = false;
    rfidInputMode = false;
  }


  // ============================
  // Memproses Event dari WebSocket
  // ============================
  client.poll();  // Memeriksa dan memproses pesan masuk dari server WebSocket secara real-time

  if (wsReconnectScheduled && millis() >= wsReconnectAt) {
    wsReconnectScheduled = false;

    if (WiFi.status() == WL_CONNECTED) {
      Serial.println("Menghubungkan ulang ke server WebSocket...");
      // Pastikan tidak ada connect ganda. Jika library Anda punya status, bisa dicek di sini.
      bool ok = client.connect(websocket_server);
      if (ok) {
        // Berhasil. Biarkan onEvents(ConnectionOpened) yang set wsConnected.
        isSubscribed = false; // agar subscribe ulang
        // Jika Anda perlu subscribe manual setelah connect, panggil di sini atau saat event opened.
        // subscribeToModeChannel();
        wsBackoffMs = 2000; // reset backoff
      } else {
        // Gagal. Jadwalkan ulang dengan backoff eksponensial.
        wsBackoffMs = min(wsBackoffMs * 2, WS_BACKOFF_MAX);
        scheduleReconnect(wsBackoffMs);
      }
    } else {
      // WiFi belum siap. Coba lagi sebentar.
      scheduleReconnect(3000);
    }
  }

  // ============================
  // Membaca Berat dari Load Cell
  // ============================
  float rawWeight = getAverageWeight(10);
  weight = applyStabilizer(rawWeight);
  // --- Deteksi overload: bila berat melewati ambang atas beberapa sampel, aktifkan proteksi ---
  if (weight > CUTOFF_UP_G) {
    overConfirmCnt++;
    if (overConfirmCnt >= OVER_CONFIRM_N) {
      // Aktifkan mode proteksi
      overloadMode = true;
      scale.power_down(); // matikan HX711 sementara
      lcdTwoLine("OVERLOAD >5kg", "Turunkan beban");
      tone(BUZZER_PIN, 2000, 150);
      // Seluruh proses normal akan diskip pada iterasi berikutnya
    }
  } else {
    overConfirmCnt = 0;
  }
  // Mengambil rata-rata berat dari 10 sampel untuk hasil yang lebih stabil
  // weight = scale.get_units(10);

  // ============================
  // Membaca Sensor DHT secara Berkala
  // ============================
  unsigned long currentMillis = millis();
  if (currentMillis - lastDHTReadMillis >= DHT_READ_INTERVAL_MS) {
    lastDHTReadMillis = currentMillis;
    readDHTSensor(); // Memanggil fungsi untuk membaca DHT
  }

  // ============================
  // Mengirim Data Suhu/Kelembaban ke API setiap 1 Jam
  // ============================
  // if (currentMillis - lastDHTApiSendMillis >= DHT_API_SEND_INTERVAL_MS) {
  //   lastDHTApiSendMillis = currentMillis;
  //   sendDHTDataToAPI("suhu-data"); // Panggil fungsi pengiriman data DHT ke API
  // }
  // unsigned long currentMinutes = (currentMillis / 1000) / 60; // Convert millis to minutes
  // int currentHour = (currentMinutes / 60) % 24;

  // if (currentMinutes % 60 == 0 && currentHour != lastSentHour) {
  //   sendDHTDataToAPI("suhu-data");
  //   lastSentHour = currentHour;
  // }

  // ============================
  // Update waktu dari NTP Client secara berkala
  // ============================
  timeClient.update(); // Panggil ini secara teratur untuk memperbarui waktu
  int currentMinuteNTP = timeClient.getMinutes(); // Ambil menit dari NTP
  int currentHourNTP = timeClient.getHours();     // Ambil jam dari NTP

  // ============================
  // Mengirim Data Suhu/Kelembaban ke API setiap awal jam (menit ke-0)
  // ============================
  // Cek jika ini adalah menit ke-0 dan jamnya berbeda dari jam terakhir dikirim
  // Ini memastikan pengiriman hanya sekali di awal setiap jam
  if (currentMinuteNTP == 0) {
    // Jika sekarang menit ke-0 DAN belum dikirim di jam ini
    if (currentHourNTP != lastSentHour) {
      Serial.println("Waktu tepat di awal jam. Mengirim data DHT.");
      sendDHTDataToAPI("suhu-data");
      lastSentHour = currentHourNTP; // Tandai jam ini sudah dikirim
      sentThisMinute = true;         // Tandai sudah dikirim pada menit ini
    }
  } else {
    // Jika bukan menit ke-0, reset flag agar siap untuk pengiriman di menit 0 berikutnya
    sentThisMinute = false;
    // Ini juga bisa mereset lastSentHour jika Anda ingin, tapi currentHourNTP != lastSentHour sudah cukup.
    // Jika ingin lebih eksplisit reset:
    // if (lastSentHour == currentHourNTP) { // Pastikan hanya mereset jika sudah dikirim di jam ini
    //     lastSentHour = -1;
    // }
  }

  // ============================
  // Mode Input RFID atau Timbangan
  // ============================
  if (rfidInputMode) {
    handleRFIDInputMode();  // Mode untuk pengguna mendaftarkan/mengganti RFID-nya
  } else if (temperatureDisplayMode) {
    displayTemperatureAndHumidity(); // Fungsi baru untuk menampilkan suhu/kelembaban
  } else {
    handleWeighingMode();   // Mode normal untuk menimbang dan mengirim data berat
  }

  // ============================
  // Mengirim Data Berat ke Server
  // ============================
  sendWeightData(
    String(weight, 1),                            // Data berat dengan 1 desimal
    message,                                      // Pesan status yang ditampilkan di LCD
    rfidInputMode ? "RFID_MODE" : (temperatureDisplayMode ? "TEMP_HUM_MODE" : "WEIGH_MODE"),   // Menentukan mode pengiriman data (RFID atau Timbangan)
    lastCardUID                                   // UID kartu RFID terakhir yang terdeteksi
  );
}

// ============================
// Konfigurasi Koneksi ke WiFi
// ============================
void connectToWiFi() {
  WiFi.mode(WIFI_STA);
  WiFi.setHostname("SmartBottleStation");

  // Mencoba koneksi ke WiFi pertama
  if (tryWiFi(WIFI_SSID, WIFI_PASSWORD)) {
    scale.tare();

    lcd.clear();
    lcd.setCursor(0, 0);
    lcd.print("Berat:");
    return;
  }

  // Jika WiFi pertama gagal, coba WiFi kedua
  if (tryWiFi(WIFI_SSID_2, WIFI_PASSWORD_2)) {
    scale.tare();

    lcd.clear();
    lcd.setCursor(0, 0);
    lcd.print("Berat:");
    return;
  }

  // Jika kedua WiFi gagal, tampilkan pesan error
  Serial.println("Gagal terhubung ke WiFi manapun!");
  lcdFull("Gagal koneksi", "Cek WiFi!");
}

// Fungsi untuk mencoba koneksi ke WiFi dengan timeout 10 detik
bool tryWiFi(const char* ssid, const char* password) {
  Serial.print("Mencoba menghubungkan ke: ");
  Serial.println(ssid);
  lcdFull("Menghubungkan ke", ssid);

  WiFi.begin(ssid, password);
  
  unsigned long startAttemptTime = millis();
  while (WiFi.status() != WL_CONNECTED) {
    delay(500);
    Serial.print(".");
    
    // Timeout setelah 10 detik
    if (millis() - startAttemptTime > 10000) {
      Serial.println("\nTimeout, mencoba jaringan lain...");
      return false;
    }
  }

  Serial.println("\nTerhubung ke WiFi dengan IP: " + WiFi.localIP().toString());
  lcdFull("Terhubung ke", ssid);
  return true;
}

// ============================
// Event Handler untuk WebSocket
// ============================
void onEvents(WebsocketsEvent event, String data) {
  if (event  == WebsocketsEvent::ConnectionOpened) {
    Serial.println("Koneksi WebSocket terbuka.");
    wsConnected = true;
    wsBackoffMs = 2000;     // reset backoff setelah sukses
  } else if (event == WebsocketsEvent::ConnectionClosed) {
    Serial.println("Connection Closed! Attempting to reconnect...");
    wsConnected = false;
    // Jangan connect di sini. Cukup jadwalkan.
    if (!wsReconnectScheduled) {
      scheduleReconnect(wsBackoffMs);
    }
  }
}

// ============================
// Fungsi untuk Mengelola Koneksi Ulang WebSocket
// ============================
// void retryConnection() {
//   retryTimer.detach();
//   retryCount = 0;
//   isSubscribed = false;

//   Serial.println("Menghubungkan ulang ke server WebSocket...");
//   client.close();
//   delay(2000);
//   client.connect(websocket_server);
// }

void scheduleReconnect(uint32_t delayMs) {
  wsReconnectScheduled = true;
  wsReconnectAt = millis() + delayMs;
}

// ============================
// Fungsi untuk Mengecek Status Berlangganan
// ============================
void checkSubscriptionStatus() {
  if (!isSubscribed && retryCount < maxRetries) {
    Serial.println("Belum menerima pesan penting, mencoba berlangganan ulang...");
    retryCount++;
  } else if (retryCount >= maxRetries) {
    Serial.println("Gagal menerima pesan setelah beberapa percobaan. Memulai ulang koneksi...");
    scheduleReconnect(wsBackoffMs);
    retryCount = 0;
  }
}

// ============================
// Fungsi untuk Berlangganan ke Mode Channel via WebSocket
// ============================
void subscribeToModeChannel() {
  String subscribeMessage = "{\"event\": \"pusher:subscribe\", \"data\": {\"channel\": \"mode-channel\"}}";
  client.send(subscribeMessage);
  Serial.println("Subscribed ke mode-channel");
}

// ============================
// Fungsi untuk Mengirim Data Berat melalui WebSocket
// ============================
void sendWeightData(String weight, String message, String mode, String rfid) {
    // Hanya kirim jika suhu/kelembaban bukan NaN (error)
  String tempStr = isnan(currentTemperature) ? "null" : String(currentTemperature, 1);
  String humStr = isnan(currentHumidity) ? "null" : String(currentHumidity, 1);

  String dataPayload = "{";
  dataPayload += "\\\"weight\\\": " + weight + ",";
  dataPayload += "\\\"message\\\": \\\"" + message + "\\\",";
  dataPayload += "\\\"mode\\\": \\\"" + mode + "\\\",";
  dataPayload += "\\\"rfid\\\": \\\"" + rfid + "\\\",";
  dataPayload += "\\\"temperature\\\": " + tempStr + ",";
  dataPayload += "\\\"humidity\\\": " + humStr + ","; 
  dataPayload += "\\\"device_id\\\": \\\"" + deviceID + "\\\"";
  dataPayload += "}";

  String jsonPayload = "{";
  jsonPayload += "\"event\": \"client-WeightEvent\",";
  jsonPayload += "\"channel\": \"private-weight-channel\",";
  jsonPayload += "\"data\": \"" + dataPayload + "\"";
  jsonPayload += "}";

  client.send(jsonPayload);;
}

void renderLastModeScreen() {
  if (rfidInputMode) {
    lcdTwoLine("Mode:", "RFID - Scan");
  } else if (temperatureDisplayMode) {
    // tampilkan suhu/kelembaban ringkas; variabel sudah ada (currentTemperature/currentHumidity)
    lcdTwoLine("Suhu/Kelemb:", 
               String(currentTemperature,1) + "C " + String(currentHumidity,1) + "%");
  } else if (isGantiBotol) {
    lcdTwoLine("Mode:", "Timbang Botol");
  } else {
    lcd.clear();
    lcd.setCursor(0, 0); lcd.print("Berat:");
    lcd.setCursor(0, 1); 
    lcd.print(String(weight,1) + " g           ");
  }
}

void splitOrWrap16x2(String s, String &l1, String &l2) {
  s.replace("\r\n", "\n");
  s.replace('\r', '\n');
  s.replace("\\n", "\n");

  int nl = s.indexOf('\n');
  if (nl >= 0) {
    l1 = s.substring(0, nl);
    l2 = s.substring(nl + 1);
  } else {
    if (s.length() <= 16) {
      l1 = s;
      l2 = "";
    } else {
      int cut = -1;
      for (int i = 0; i < 16 && i < (int)s.length(); ++i)
        if (s[i] == ' ') cut = i;
      if (cut == -1) cut = 16;
      l1 = s.substring(0, cut);
      int start = (cut < (int)s.length() && s[cut] == ' ') ? cut + 1 : cut;
      l2 = s.substring(start);
    }
  }

  if (l1.length() > 16) l1 = l1.substring(0, 16);
  if (l2.length() > 16) {
    l2 = l2.substring(0, 13) + "...";
  }
}

void lcdShowMessage16x2(const String &msg) {
  String a, b;
  splitOrWrap16x2(msg, a, b);
  lcd.clear();
  lcd.setCursor(0, 0); lcd.print(a);
  lcd.setCursor(0, 1); lcd.print(b);
}

// ============================
// Fungsi untuk Menangani Pesan Masuk dari WebSocket
// ============================
void onMessageReceived(WebsocketsMessage message) {
  Serial.print("Received Message: ");
  Serial.println(message.data());

  // ============================
  // Parsing JSON Utama
  // ============================
  DeserializationError error = deserializeJson(doc, message.data());

  if (!error) {
    const char* eventType = doc["event"];

    if (strcmp(eventType, "pusher:connection_established") == 0) {
      Serial.println("Koneksi WebSocket berhasil, menunggu pesan lebih lanjut...");
      subscribeToModeChannel();
      isSubscribed = true;
      retryTimer.detach();
      return;
    }

    // ============================
    // Memproses Event "ModeEvent"
    // ============================
    if (strcmp(eventType, "ModeEvent") == 0) {

      const char* dataStr = doc["data"];
      DeserializationError dataError = deserializeJson(dataDoc, dataStr);

      if (!dataError) {
        String receivedDeviceID = dataDoc["device_id"].as<String>();
        
        if (receivedDeviceID.length() > 0 && receivedDeviceID != deviceID) {
          Serial.print("Message not for this device. Expected: " + deviceID + ", Received: " + receivedDeviceID);
          return;
        }

        // String mode = dataDoc["message"].as<String>();
        String msgField = dataDoc["message"].as<String>();
        String mode, textPayload;
        parseModeAndText(msgField, mode, textPayload);
        user_id = dataDoc["user_id"].as<int>();

        Serial.println("Mode updated to: " + mode);
        Serial.println("User_id: " + String(user_id));

        // ============================
        // Mengubah Mode Berdasarkan Pesan
        // ============================
        if (mode == "MODE_BUZZER" || mode == "BUZZER_MODE") {
          bool prevRFID  = rfidInputMode;
          bool prevGanti = isGantiBotol;
          bool prevTemp  = temperatureDisplayMode;

          // pause aktivitas lain
          rfidInputMode = false; isGantiBotol = false; temperatureDisplayMode = false;

          // tampilkan pesan & bunyikan 10 detik (blocking sesuai permintaan)
          lcdShowMessage16x2(textPayload.length() ? textPayload : "Notifikasi");
          tone(BUZZER_PIN,1535,5000);
          delay(30000);

          // pulihkan
          rfidInputMode = prevRFID; isGantiBotol = prevGanti; temperatureDisplayMode = prevTemp;
          renderLastModeScreen();
        } else if (mode == "RFID_MODE") {
          Serial.println("Switching to RFID Mode");
          isGantiBotol = false;
          rfidInputMode = true;
        } else if (mode == "WEIGH_MODE") {
          Serial.println("Switching to Weighing Mode");
          lcd.clear();
          lcd.setCursor(0, 0);
          lcd.print("Berat:");
          isGantiBotol = false;
          rfidInputMode = false;
        } else if (mode == "TARE_SCALE") {
          tareScale();
          lcd.clear();
          lcd.setCursor(0, 0);
          if(isGantiBotol){
            lcd.print("Timbang Botol");
          } else {
            lcd.print("Berat:");
          }
          rfidInputMode = false;
        } else if (mode == "GANTI_BOTOL") {
          lcd.clear();
          lcd.setCursor(0, 0);
          lcd.print("Timbang Botol");
          isGantiBotol = true;
          rfidInputMode = false;
        }
      } else {
        Serial.println("Failed to parse inner JSON data");
      }
    }
  } else {
    Serial.println("Failed to parse JSON");
  }
}

// ============================
// Fungsi untuk Menampilkan pesan di LCD
// ============================
void lcdFull(String baris1, String baris2){
    lcd.clear();
    lcd.setCursor(0, 0);
    lcd.print(baris1);
    lcd.setCursor(0, 1);
    lcd.print(baris2);
}

void lcdTwoLine(const String& l1, const String& l2) {
  lcd.clear();
  lcd.setCursor(0, 0);
  lcd.print(l1.length() > 16 ? l1.substring(0,16) : l1);
  lcd.setCursor(0, 1);
  lcd.print(l2.length() > 16 ? l2.substring(0,16) : l2);
}

// ============================
// Stabilizer: zero clamp + rounding + hold/hysteresis
// ============================
float applyStabilizer(float w) {
  // Zero clamp kecil
  if (fabsf(w) < ZERO_CLAMP_G) w = 0.0f;

  // Bulatkan ke 1 gram
  float cand = (RES_STEP_G > 0 ? (RES_STEP_G * roundf(w / RES_STEP_G)) : w);

  // Masukkan ke ring buffer untuk cek stabilitas
  stabRing[stabIdx++] = cand;
  if (stabIdx >= STAB_WIN) { stabIdx = 0; stabFilled = true; }

  // Hitung rentang max-min
  int n = stabFilled ? STAB_WIN : stabIdx;
  float vmin = cand, vmax = cand;
  for (int i = 0; i < n; i++) {
    if (stabRing[i] < vmin) vmin = stabRing[i];
    if (stabRing[i] > vmax) vmax = stabRing[i];
  }
  bool stableNow = ((vmax - vmin) <= STABLE_SPAN_G);

  if (!displayInit_stab) {
    displayWeight_stab = cand;
    displayInit_stab = true;
    return displayWeight_stab;
  }

  float diff = fabsf(cand - displayWeight_stab);

  if (stableNow) {
    if (diff >= UPDATE_THRESH_G) {
      displayWeight_stab = cand;
    }
    // jika stabil dan beda kecil, tahan nilai lama
  } else {
    if (diff > RELEASE_EXTRA_G) {
      displayWeight_stab = cand;
    }
    // jika belum stabil dan beda kecil, tetap tahan
  }

  return displayWeight_stab;
}

// ============================
// Fungsi untuk mendapatkan nilai rata-rata berat
// ============================
float getAverageWeight(int samples) {
  float readings[samples];
  
  for (int i = 0; i < samples; i++) {
    readings[i] = scale.get_units();
    delay(50);
  }

  std::sort(readings, readings + samples);
  if (samples % 2 == 0) {
    return (readings[samples/2 - 1] + readings[samples/2]) / 2.0;
  } else {
    return readings[samples/2];
  }
}

// ============================
// Fungsi untuk tare timbangan ke nol
// ============================
void tareScale() {
  scale.tare();
  lcd.clear();
  lcd.setCursor(0, 0);
  lcd.print("Timbangan Ditera");
  delay(2000);
  lcd.clear();
  lcd.setCursor(0, 0);
  lcd.print("Simpan Barang");
}

// ============================
// Fungsi untuk mode timbangan
// ============================
void handleWeighingMode() {
  message = "";
  Serial.print("Weight: ");
  Serial.println(weight, 1);

  // ============================
  // Cek apakah ada beban melebih treshold di timbangan
  // ============================
  if (!isWaitingForRFID) {
    lcd.setCursor(0, 1);
    if(isGantiBotol){
      lcd.print("Berat: ");
      lcd.print(weight, 1);
      lcd.print(" g            ");  
    } else {
      lcd.print(weight, 1);
      lcd.print(" g            ");
    }


    if (checkRFIDCard()) {
      lcdFull("RFID Terdeteksi:", lastCardUID);
      delay(2000);
      lcd.clear();
      lcd.setCursor(0, 0);
      if(isGantiBotol){
        lcd.print("Timbang Botol");
      } else {
        lcd.print("Berat:");
      }
    }

    if (weight > 5) {
      delay(2000);
      isWaitingForRFID = true;
      lcd.clear();
      lcd.setCursor(0, 0);
      lcd.print("Scan Kartu Anda");
      message="Scan Kartu Anda";
    }

    delay(500);
  } else {
    message="Scan Kartu Anda";
    lcd.setCursor(0, 1);
    lcd.print("Berat: ");
    lcd.print(weight, 1);
    lcd.print(" g            ");

    if (checkRFIDCard()) {
      lcd.clear();
      lcd.setCursor(0, 0);
      lcd.print("RFID Diterima");
      delay(2000);

    sendDataToAPI(
      "sensor-data",
      "{\"rfid_tag\":\"" + lastCardUID +
      "\",\"weight\":" + String(weight, 1) +
      ",\"ganti_botol\":" + (isGantiBotol ? "true" : "false") +
      ",\"temperature\":" + (isnan(currentTemperature) ? "null" : String(currentTemperature)) +
      ",\"humidity\":" + (isnan(currentHumidity) ? "null" : String(currentHumidity)) +
      ",\"device_id\":\"" + deviceID + "\"" +
      "}"
    );

      isWaitingForRFID = false;
      lcd.clear();
      lcd.setCursor(0, 0);
      lcd.print("Berat:");
    } else {
      if (weight < 5) {
        scale.tare();
        lcd.clear();
        lcd.setCursor(0, 0);
        if(isGantiBotol){
          lcd.print("Timbang Botol");
        } else {
          lcd.print("Berat:");
        }
        isWaitingForRFID = false;    
      }
    }
  }
}

// ============================
// Fungsi untuk cek apakah ada RFID yang di scan dan membaca UID-nya
// ============================
bool checkRFIDCard() {
  if (mfrc522.PICC_IsNewCardPresent() && mfrc522.PICC_ReadCardSerial()) {
    lastCardUID = "";
    for (byte i = 0; i < mfrc522.uid.size; i++) {
      lastCardUID += String(mfrc522.uid.uidByte[i] < 0x10 ? "0" : "") +
                     String(mfrc522.uid.uidByte[i], HEX);
    }
    lastCardUID.toUpperCase();
    Serial.println("Card UID: " + lastCardUID);
    message = "RFID Terbaca";
    mfrc522.PICC_HaltA();
    return true;
  }
  return false;
}

// ============================
// Fungsi untuk mode RFID
// ============================
void handleRFIDInputMode() {
  if (user_id == 0) {
    delay(2000);
    message = "Tap RFID Anda";
    lastCardUID = "";
    lcdFull("Tap RFID Anda", "Saat Ini");

    if (checkRFIDCard()) {
      lcdFull("RFID Tercatat:", lastCardUID);
      delay(2000);
      
      getUserFromRFID("users/rfid", "{\"rfid_tag\":\"" + lastCardUID + "\"}");
    }
  } else {
    delay(2000);
    message = "Tap RFID Anda";
    lastCardUID = "";
    lcd.clear();
    lcd.setCursor(0, 0);
    lcd.print("Tap RFID Anda");

    if (checkRFIDCard()) {
      lcdFull("RFID Tercatat:", lastCardUID);
      delay(2000);
      
      updateDataToAPI("users/" + String(user_id) + "/rfid", "{\"rfid_tag\":\"" + lastCardUID + "\"}");
    }
  }

}

// ============================
// Fungsi untuk Membaca Data DHT
// ============================
void readDHTSensor() {
  sensors_event_t event;

  // Baca suhu
  dht.temperature().getEvent(&event);
  if (!isnan(event.temperature)) {
    currentTemperature = event.temperature; // Update variabel global
    Serial.print(F("Suhu: "));
    Serial.print(currentTemperature);
    Serial.println(F(" *C"));
  } else {
    Serial.println(F("Error membaca suhu!"));
    currentTemperature = NAN;
  }

  // Baca kelembaban
  dht.humidity().getEvent(&event);
  if (!isnan(event.relative_humidity)) {
    currentHumidity = event.relative_humidity;
    Serial.print(F("Kelembaban: "));
    Serial.print(currentHumidity);
    Serial.println(F(" %"));
  } else {
    Serial.println(F("Error membaca kelembaban!"));
    currentHumidity = NAN;
  }
}

// ============================
// Fungsi untuk menampilkan Suhu dan Kelembaban di LCD
// ============================
void displayTemperatureAndHumidity() {
  lcd.clear();
  lcd.setCursor(0, 0);
  lcd.print("Suhu: ");
  // Pastikan currentTemperature bukan NaN sebelum ditampilkan
  if (!isnan(currentTemperature)) {
    lcd.print(currentTemperature, 1); // Tampilkan suhu dengan 1 desimal
    lcd.print(" C");
  } else {
    lcd.print("N/A"); // Not Available
  }

  lcd.setCursor(0, 1);
  lcd.print("Lembab: ");
  // Pastikan currentHumidity bukan NaN sebelum ditampilkan
  if (!isnan(currentHumidity)) {
    lcd.print(currentHumidity, 1); // Tampilkan kelembaban dengan 1 desimal
    lcd.print(" %");
  } else {
    lcd.print("N/A"); // Not Available
  }
  delay(500); // Beri sedikit delay agar tampilan tidak berkedip terlalu cepat
}

// ============================
// Fungsi untuk mengatur header HTTP yang dibutuhkan
// ============================
void setHeaders(HTTPClient &http) {
  http.addHeader("Content-Type", "application/json");
  http.addHeader("Cookie", 
    "XSRF-TOKEN=eyJpdiI6ImY4dHg5RVZLakZTaVcyeDhsTWFxc3c9PSIsInZhbHVlIjoicmdPNkc3N0lTRWxCb1VhdUp4OHQ2VmYyZlphSVc4Q2U3OTh0S0RBTDV0cXRoUzRzbEQwcXJPWkNXRGlmSlRuWW8waEI5S0toalM1VkczRWhtSFVIblJMS2FpUUl1MVRiaUprNWlRSDk4VzJlV2JnNDJ2NTVndUhDd3VqNDZBSTkiLCJtYWMiOiIwMzBkOWFiOTY2ZGFmZWFiMjM1MTM5YjVlNTk4MjJhYTIzMDBmOWU4NjdkYTcxMzQwNTgyMDQwMGExODdmNGE3IiwidGFnIjoiIn0%3D;" 
    "stationbottle_session=eyJpdiI6InpQZzJmZ1lvTnpzOHlSTFNTNkgvamc9PSIsInZhbHVlIjoiODJNb2hrbVpvTHdXT0RKS0F5Wm1JQ0NlWGRvZkJBSTlkMU9YQUZuNU1mOWJpT2kzRVczcitDYmxERVpjeUZEcDNQUUNFaURSTnljNlJjRzk4Q3lkRGxVZVFvTDJGL3RJNitscUppOU5kc1MzMThRaGJ3bEkxakZwY2Z0T2ZheXAiLCJtYWMiOiI0MTVmOWVmYWNmNzM1YTMzYTE1NDlmYWJkNTk0ZjUwODkxM2MzMmVjMmUwYTdjMjUwZTRkOWI1NzZhNTIxMWU5IiwidGFnIjoiIn0%3D");
  http.addHeader("User-Agent", 
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/132.0.0.0 Safari/537.36");
}

// ============================
// Fungsi untuk mencoba kembali permintaan HTTP jika gagal
// ============================
int retryRequest(HTTPClient &http, String payload, String method) {
  int attempts = 3;
  int httpCode = 0;

  while (attempts-- > 0) {
    Serial.println("METHOD : " + method);
    if (method == "POST") {
      httpCode = http.POST(payload);
    } else if (method == "PUT") {
      httpCode = http.PUT(payload);
    } else if (method == "GET") {
      httpCode = http.GET();
    }

    if (httpCode > 0) {
      return httpCode;
    } else {
      Serial.println("Coba Lagi... Sisa Percobaan: " + String(attempts));
      delay(1000);
    }
  }
  return httpCode;
}

// ============================
// Fungsi untuk mengambil URL NGROK dari Backend Server
// ============================
void getNGROKUrl(String API_URL) {
  if (WiFi.status() == WL_CONNECTED) {
    HTTPClient http;
    String fullURL = HOST_URL + API_URL;

    Serial.println("Getting data from API...");
    Serial.println("Full URL: " + fullURL);

    http.begin(fullURL);
    setHeaders(http);

    int httpCode = retryRequest(http, "", "GET");

    if (httpCode > 0) {
      String response = http.getString();
      Serial.println("Response: " + response);

      if (httpCode == 200 || httpCode == 201) {

        DeserializationError error = deserializeJson(doc512, response);
        if (error) {
          Serial.print("JSON Parsing Failed: ");
          Serial.println(error.c_str());
          return;
        }

        const char* websocket_url = doc512["websocket_url"].as<const char*>();
        static char websocket_buffer[256];
        snprintf(websocket_buffer, sizeof(websocket_buffer),
          "ws://%s/app/stationbottlebe_pusher?protocol=7&client=Arduino&version=1.0&transport=websocket", websocket_url);
        websocket_server = websocket_buffer;
      } else {
        Serial.println("Unexpected HTTP response code: " + String(httpCode));
      }
    } else {
      Serial.println("Error mengambil data: " + String(httpCode));
    }
    http.end();
  } else {
    Serial.println("WiFi not connected. Data not sent.");
    lcdFull("WiFi tidak", "Terhubung");
  }
}

// ============================
// Fungsi untuk mendapatkan data user dari RFID
// ============================
void getUserFromRFID(String API_URL, String payload) {
  if (WiFi.status() == WL_CONNECTED) {
    HTTPClient http;
    String fullURL = HOST_URL + API_URL;

    Serial.println("Mengambil data dari Database...");
    lcdFull("Mengambil data", "dari Database...");
    Serial.println("Payload: " + payload);
    

    http.begin(fullURL);
    setHeaders(http);

    int httpCode = retryRequest(http, payload, "POST");

    if (httpCode > 0) {
      Serial.println("HTTP Code: " + String(httpCode));
      String response = http.getString();
      Serial.println("Response: " + response);

      if (httpCode == 404) {
        Serial.println("Error 404: User Tidak DItemukan.");
        message = "User Tidak Ditemukan.";
        lcdFull("User Tidak", "Ditemukan");
        delay(2000);
      } else if (httpCode == 201 || httpCode == 200) {
        Serial.println("Data User Ditemukan.");
        message = "Data User Ditemukan.";
        lcdFull("Data User", "Ditemukan");

        DeserializationError error = deserializeJson(doc1024, response);

        if (error) {
          Serial.print("Gagal mem-parsing JSON: ");
          Serial.println(error.c_str());
          return;
        }

        // Ambil ID user
        int userId = doc1024["data"]["id"];
        Serial.print("User ID: ");
        Serial.println(userId);
        user_id=userId;
        delay(2000);
      } else {
        Serial.println("Error tidak terduga, : " + String(httpCode));
        message = "Error tidak terduga, " + String(httpCode) + ".";
        lcdFull("HTTP error:", String(httpCode));
        delay(2000);
      }
    } else {
      Serial.println("Error mengirim data: " + String(httpCode));
      message = "Error mengirim data, " + String(httpCode) + ".";
      lcdFull("Error Mengirim", "Data:" + String(httpCode));
      delay(2000);
    }
    http.end();
  } else {
    Serial.println("WiFi tidak terhubung. Data tidak terkirim.");
    lcdFull("WiFi tidak", "Terhubung");
  }
}

// ============================
// Fungsi untuk mengirim data ke API
// ============================
void sendDataToAPI(String API_URL, String payload) {
  if (WiFi.status() == WL_CONNECTED) {
    HTTPClient http;
    String fullURL = HOST_URL + API_URL;

    Serial.println("Mengirim data ke Database...");
    lcdFull("Mengirim data ke", "Database...");
    Serial.println("Payload: " + payload);
    
    http.begin(fullURL);
    setHeaders(http);

    int httpCode = retryRequest(http, payload, "POST");

    if (httpCode > 0) {
      Serial.println("HTTP Code: " + String(httpCode));
      String response = http.getString();
      Serial.println("Response: " + response);

      if (httpCode == 404) {
        Serial.println("Error 404: RFID Tidak Terdaftar.");
        message = "RFID Tidak Terdaftar.";
        lcdFull("RFID Tidak", "Terdaftar");
        delay(2000);
      } else if (httpCode == 201 || httpCode == 200) {
        Serial.println("Data Berhasil Dikirim.");
        message = "Data Berhasil Dikirim.";
        lcdFull("Data Berhasil", "Dikirim");
        isGantiBotol = false;
        user_id=0;
        delay(2000);
      } else {
        Serial.println("Error tidak terduga, : " + String(httpCode));
        message = "Error tidak terduga, " + String(httpCode) + ".";
        lcdFull("HTTP error:", String(httpCode));
        delay(2000);
      }
    } else {
      Serial.println("Error mengirim data: " + String(httpCode));
      message = "Error mengirim data, " + String(httpCode) + ".";
      lcdFull("Error Mengirim", "Data:" + String(httpCode));
      delay(2000);
    }
    http.end();
  } else {
    Serial.println("WiFi tidak terhubung. Data tidak terkirim.");
    lcdFull("WiFi tidak", "Terhubung");
  }
}

// ============================
// Fungsi untuk memperbarui data di API
// ============================
void updateDataToAPI(String API_URL, String payload) {
  if (WiFi.status() == WL_CONNECTED) {
    HTTPClient http;
    String fullURL = HOST_URL + API_URL;

    Serial.println("Memperbarui Data di Database...");
    lcdFull("Memperbarui Data", " di Database...");
    Serial.println("Payload: " + payload);

    http.begin(fullURL);
    setHeaders(http);

    int httpCode = retryRequest(http, payload, "PUT");

    if (httpCode > 0) {
      Serial.println("HTTP Code: " + String(httpCode));
      String response = http.getString();
      Serial.println("Response: " + response);

      if (httpCode == 404) {
        Serial.println("Error 404: User tidak ditemukan.");
        message = "User tidak ditemukan.";
        lcdFull("User tidak", "ditemukan");
        delay(2000);
      } else if (httpCode == 422) {
        Serial.println("Validasi Gagal, RFID telah digunakan");
        message = "RFID telah digunakan.";
        lcdFull("RFID telah", "digunakan");
        delay(2000);
      } else if (httpCode == 201 || httpCode == 200) {
        rfidInputMode = false;
        Serial.println("Profil berhasil diperbarui.");
        message = "Profil berhasil diperbarui.";
        lcdFull("Profil berhasil", "diperbarui");
        user_id=0;
        delay(2000);
      } else {
        Serial.println("Error tidak terduga: " + String(httpCode));
        message = "Error tidak terduga: " + String(httpCode) + ".";
        lcdFull("HTTP error:", String(httpCode));
        delay(2000);
      }
    } else {
      Serial.println("Error mengirim data: " + String(httpCode));
      message = "Error mengirim data: " + String(httpCode) + ".";
      lcdFull("Error Mengirim", "Data:" + String(httpCode));
      delay(2000);
    }
    http.end();
  } else {
    Serial.println("WiFi tidak terhubung. Data tidak terkirim.");
    lcdFull("Wifi Tidak", "Terhubung");
  }
}

// ============================
// Fungsi untuk mengirim data Suhu & Kelembaban ke API (ke tabel suhu_data)
// ============================
void sendDHTDataToAPI(String API_URL) {
  if (WiFi.status() == WL_CONNECTED) {
    HTTPClient http;
    String fullURL = HOST_URL + API_URL;

    // Pastikan suhu dan kelembaban memiliki nilai yang valid
    String tempStr = isnan(currentTemperature) ? "null" : String(currentTemperature, 1);
    String humStr = isnan(currentHumidity) ? "null" : String(currentHumidity, 1);

    // Buat payload JSON
    String payload = "{";
    payload += "\"temperature\":" + tempStr + ",";
    payload += "\"humidity\":" + humStr + ",";
    payload += "\"device_id\":\"" + deviceID + "\"";
    payload += "}";

    Serial.println("Mengirim data Suhu/Kelembaban ke Database...");
    Serial.println("Payload Suhu: " + payload);

    http.begin(fullURL);
    setHeaders(http); // Pastikan setHeaders juga di panggil

    int httpCode = retryRequest(http, payload, "POST"); // Menggunakan POST untuk menyimpan data

    if (httpCode > 0) {
      Serial.println("HTTP Code Suhu: " + String(httpCode));
      String response = http.getString();
      Serial.println("Response Suhu: " + response);

      if (httpCode == 201 || httpCode == 200) {
        Serial.println("Data Suhu/Kelembaban Berhasil Dikirim.");
        // lcdFull("Suhu & Lembab", "Berhasil Dikirim!"); // Opsional: tampilkan di LCD sebentar
        // delay(1500); // Opsional
        // Tidak perlu mengubah mode LCD utama setelah ini, karena ini adalah proses latar belakang
      } else {
        Serial.println("Error tidak terduga saat kirim Suhu/Lembab: " + String(httpCode));
        // lcdFull("Error Suhu:", String(httpCode)); // Opsional: tampilkan di LCD sebentar
        // delay(1500); // Opsional
      }
    } else {
      Serial.println("Error mengirim data Suhu/Kelembaban: " + String(httpCode));
      // lcdFull("Error Kirim", "Suhu:" + String(httpCode)); // Opsional: tampilkan di LCD sebentar
      // delay(1500); // Opsional
    }
    http.end();
  } else {
    Serial.println("WiFi tidak terhubung. Data Suhu/Kelembaban tidak terkirim.");
    // lcdFull("WiFi tidak", "Terhubung (Suhu)"); // Opsional: tampilkan di LCD sebentar
    // delay(1500); // Opsional
  }
}