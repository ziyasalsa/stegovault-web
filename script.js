/* =========================================================
   StegoVault — Core Engine (LSB Steganography + RC4 + CRC32)
   ========================================================= */

const MAGIC = [83, 84, 71, 49]; // "STG1"
const HEADER_SIZE = 12; // 4B Magic + 4B Payload Length + 4B CRC32

// State untuk pengujian otomatis di Tab Lab
let latestStegoState = {
  canvas: null,
  imageData: null,
  password: "",
  packetByteLength: 0,
  sourceFileName: ""
};

/* ---------- 1. Utilitas Kriptografi & Integritas ---------- */

// Stream Cipher RC4 (murni JS agar jalan di file:// maupun localhost)
function rc4Cipher(bytes, keyStr) {
  const keyBytes = new TextEncoder().encode(keyStr || "stegovault-default-key");
  const S = new Uint8Array(256);
  for (let i = 0; i < 256; i++) S[i] = i;

  let j = 0;
  for (let i = 0; i < 256; i++) {
    j = (j + S[i] + keyBytes[i % keyBytes.length]) & 255;
    [S[i], S[j]] = [S[j], S[i]];
  }

  const output = new Uint8Array(bytes.length);
  let i = 0;
  j = 0;
  for (let k = 0; k < bytes.length; k++) {
    i = (i + 1) & 255;
    j = (j + S[i]) & 255;
    [S[i], S[j]] = [S[j], S[i]];
    const keystreamByte = S[(S[i] + S[j]) & 255];
    output[k] = bytes[k] ^ keystreamByte;
  }
  return output;
}

// Tabel & Fungsi Checksum CRC32 untuk mendeteksi kerusakan bit
const CRC_TABLE = (() => {
  const table = new Uint32Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i;
    for (let k = 0; k < 8; k++) {
      c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    }
    table[i] = c >>> 0;
  }
  return table;
})();

function crc32(bytes) {
  let crc = 0xffffffff;
  for (let i = 0; i < bytes.length; i++) {
    crc = CRC_TABLE[(crc ^ bytes[i]) & 0xff] ^ (crc >>> 8);
  }
  return (crc ^ 0xffffffff) >>> 0;
}

function uint32ToBytes(num) {
  return new Uint8Array([
    (num >>> 24) & 0xff,
    (num >>> 16) & 0xff,
    (num >>> 8) & 0xff,
    num & 0xff
  ]);
}

function bytesToUint32(bytes, offset = 0) {
  return (
    ((bytes[offset] << 24) |
      (bytes[offset + 1] << 16) |
      (bytes[offset + 2] << 8) |
      bytes[offset + 3]) >>>
    0
  );
}

/* ---------- 2. Algoritma Steganografi LSB ---------- */

function buildPacket(message, password) {
  const plainBytes = new TextEncoder().encode(message);
  const checksum = crc32(plainBytes);
  const cipherBytes = rc4Cipher(plainBytes, password);

  const packet = new Uint8Array(HEADER_SIZE + cipherBytes.length);
  packet.set(MAGIC, 0);
  packet.set(uint32ToBytes(cipherBytes.length), 4);
  packet.set(uint32ToBytes(checksum), 8);
  packet.set(cipherBytes, 12);

  return packet;
}

function embedLSB(imageData, packet) {
  const data = imageData.data;
  const totalBits = packet.length * 8;
  const maxBits = (data.length / 4) * 3; // 3 bit per piksel (R, G, B)

  if (totalBits > maxBits) {
    throw new Error(
      `Pesan terlalu besar! Maksimum ${Math.floor(maxBits / 8) - HEADER_SIZE} byte untuk gambar ini.`
    );
  }

  // Pastikan saluran Alpha = 255 agar terhindar dari premultiplied alpha browser
  for (let i = 3; i < data.length; i += 4) {
    data[i] = 255;
  }

  let bitIdx = 0;
  for (let i = 0; i < data.length && bitIdx < totalBits; i++) {
    if ((i + 1) % 4 === 0) continue; // Lewati Alpha
    const byteIdx = Math.floor(bitIdx / 8);
    const bitPos = 7 - (bitIdx % 8);
    const bit = (packet[byteIdx] >> bitPos) & 1;

    data[i] = (data[i] & 0xfe) | bit;
    bitIdx++;
  }

  return imageData;
}

function extractBytesLSB(imageData, byteCount, startByte = 0) {
  const data = imageData.data;
  const result = new Uint8Array(byteCount);
  const startBit = startByte * 8;
  const endBit = (startByte + byteCount) * 8;
  let bitIdx = 0;

  for (let i = 0; i < data.length && bitIdx < endBit; i++) {
    if ((i + 1) % 4 === 0) continue;
    if (bitIdx >= startBit) {
      const relBit = bitIdx - startBit;
      const byteIdx = Math.floor(relBit / 8);
      const bitPos = 7 - (relBit % 8);
      result[byteIdx] |= (data[i] & 1) << bitPos;
    }
    bitIdx++;
  }
  return result;
}

function decodeLSB(imageData, password) {
  const maxBytes = Math.floor(((imageData.data.length / 4) * 3) / 8);
  if (maxBytes < HEADER_SIZE) {
    return { ok: false, reason: "Resolusi gambar terlalu kecil." };
  }

  const header = extractBytesLSB(imageData, HEADER_SIZE, 0);
  const magicMatch = MAGIC.every((val, idx) => header[idx] === val);

  if (!magicMatch) {
    return {
      ok: false,
      reason:
        "Header steganografi (STG1) rusak atau hilang akibat kompresi lossy / tidak ada pesan tersembunyi."
    };
  }

  const payloadLen = bytesToUint32(header, 4);
  const storedCrc = bytesToUint32(header, 8);

  if (payloadLen === 0 || HEADER_SIZE + payloadLen > maxBytes) {
    return {
      ok: false,
      reason: "Metadata panjang pesan rusak (corrupt) akibat perubahan nilai piksel."
    };
  }

  const cipherBytes = extractBytesLSB(imageData, payloadLen, HEADER_SIZE);
  const decryptedBytes = rc4Cipher(cipherBytes, password);
  const computedCrc = crc32(decryptedBytes);

  if (computedCrc !== storedCrc) {
    return {
      ok: false,
      reason:
        "Checksum CRC32 tidak cocok! Password salah atau bit ciphertext rusak akibat kompresi."
    };
  }

  const text = new TextDecoder().decode(decryptedBytes);
  return { ok: true, message: text };
}

/* ---------- 3. Utilitas Gambar & UI ---------- */

function loadImageFromFile(file) {
  return new Promise((resolve, reject) => {
    const reader = new FileReader();
    reader.onload = (e) => loadImageFromDataURL(e.target.result).then(resolve).catch(reject);
    reader.onerror = () => reject(new Error("Gagal membaca file gambar."));
    reader.readAsDataURL(file);
  });
}

function loadImageFromDataURL(dataUrl) {
  return new Promise((resolve, reject) => {
    const img = new Image();
    img.onload = () => resolve(img);
    img.onerror = () => reject(new Error("Format gambar tidak dapat dimuat."));
    img.src = dataUrl;
  });
}

function showStatus(el, type, text) {
  el.className = `status-box ${type}`;
  el.textContent = text;
  el.classList.remove("hidden");
}

function switchTab(tabName) {
  document.querySelectorAll(".tab-btn").forEach((btn) => {
    btn.classList.toggle("active", btn.dataset.tab === tabName);
  });
  document.querySelectorAll(".tab-panel").forEach((panel) => {
    panel.classList.toggle("active", panel.id === `tab-${tabName}`);
  });
}

/* ---------- 4. Event Handlers ---------- */

// Navigasi Tab
document.querySelectorAll(".tab-btn").forEach((btn) => {
  btn.addEventListener("click", () => switchTab(btn.dataset.tab));
});

// Upload Gambar Encode
const encodeFileInput = document.getElementById("encodeFile");
const encodeCanvas = document.getElementById("encodeCanvas");
const encodeCtx = encodeCanvas.getContext("2d", { willReadFrequently: true });
let loadedSourceImg = null;

encodeFileInput.addEventListener("change", async (e) => {
  const file = e.target.files[0];
  if (!file) return;

  try {
    loadedSourceImg = await loadImageFromFile(file);
    encodeCanvas.width = loadedSourceImg.width;
    encodeCanvas.height = loadedSourceImg.height;
    encodeCtx.fillStyle = "#FFFFFF";
    encodeCtx.fillRect(0, 0, encodeCanvas.width, encodeCanvas.height);
    encodeCtx.drawImage(loadedSourceImg, 0, 0);

    encodeCanvas.classList.remove("hidden");
    document.getElementById("encodePlaceholder").classList.add("hidden");

    const maxChars = Math.floor((loadedSourceImg.width * loadedSourceImg.height * 3) / 8) - HEADER_SIZE;
    document.getElementById("encodeImageMeta").textContent =
      `File: ${file.name} (${file.type || "image"}) • ${loadedSourceImg.width}×${loadedSourceImg.height} px`;
    document.getElementById("capacityInfo").textContent =
      `Kapasitas maksimum pesan: ±${maxChars.toLocaleString("id-ID")} byte`;
    latestStegoState.sourceFileName = file.name;
  } catch (err) {
    showStatus(document.getElementById("encodeStatus"), "error", err.message);
  }
});

// Proses Encode
document.getElementById("btnEncode").addEventListener("click", () => {
  const statusEl = document.getElementById("encodeStatus");
  const key = document.getElementById("encodeKey").value.trim();
  const message = document.getElementById("encodeMessage").value;

  if (!loadedSourceImg) {
    return showStatus(statusEl, "error", "Pilih gambar awal terlebih dahulu.");
  }
  if (!key) {
    return showStatus(statusEl, "error", "Masukkan kunci enkripsi (password).");
  }
  if (!message) {
    return showStatus(statusEl, "error", "Pesan rahasia tidak boleh kosong.");
  }

  try {
    // Gambar ulang agar bersih sebelum embed
    encodeCtx.fillStyle = "#FFFFFF";
    encodeCtx.fillRect(0, 0, encodeCanvas.width, encodeCanvas.height);
    encodeCtx.drawImage(loadedSourceImg, 0, 0);

    const imgData = encodeCtx.getImageData(0, 0, encodeCanvas.width, encodeCanvas.height);
    const packet = buildPacket(message, key);
    embedLSB(imgData, packet);
    encodeCtx.putImageData(imgData, 0, 0);

    // Simpan snapshot untuk Lab Analisa Format
    const savedCopy = new Uint8ClampedArray(imgData.data);
    latestStegoState = {
      canvas: encodeCanvas,
      imageData: { data: savedCopy, width: encodeCanvas.width, height: encodeCanvas.height },
      password: key,
      packetByteLength: packet.length,
      sourceFileName: latestStegoState.sourceFileName
    };

    document.getElementById("downloadControls").classList.remove("hidden");
    showStatus(
      statusEl,
      "success",
      `Berhasil! ${packet.length} byte (header + ciphertext) telah disisipkan ke LSB. Unduh sebagai .PNG agar pesan tetap utuh.`
    );
  } catch (err) {
    showStatus(statusEl, "error", err.message);
  }
});

// Unduh Stego-Image (PNG / WEBP / JPEG)
document.querySelectorAll("[data-download]").forEach((btn) => {
  btn.addEventListener("click", () => {
    if (!latestStegoState.canvas) return;
    const fmt = btn.dataset.download;
    const mimeMap = { png: "image/png", webp: "image/webp", jpeg: "image/jpeg" };
    const qualityMap = { png: 1.0, webp: 0.9, jpeg: 0.92 };

    const dataUrl = latestStegoState.canvas.toDataURL(mimeMap[fmt], qualityMap[fmt]);
    const link = document.createElement("a");
    link.href = dataUrl;
    link.download = `stego-result.${fmt}`;
    link.click();
  });
});

document.getElementById("btnGoToLab").addEventListener("click", () => {
  switchTab("analysis");
  runConversionLab();
});

// Upload & Proses Decode
const decodeCanvas = document.getElementById("decodeCanvas");
const decodeCtx = decodeCanvas.getContext("2d", { willReadFrequently: true });
let loadedDecodeImg = null;

document.getElementById("decodeFile").addEventListener("change", async (e) => {
  const file = e.target.files[0];
  if (!file) return;

  try {
    loadedDecodeImg = await loadImageFromFile(file);
    decodeCanvas.width = loadedDecodeImg.width;
    decodeCanvas.height = loadedDecodeImg.height;
    decodeCtx.drawImage(loadedDecodeImg, 0, 0);

    decodeCanvas.classList.remove("hidden");
    document.getElementById("decodePlaceholder").classList.add("hidden");
    document.getElementById("decodeImageMeta").textContent =
      `File uji: ${file.name} (${file.type || "image"}) • ${loadedDecodeImg.width}×${loadedDecodeImg.height} px`;
  } catch (err) {
    showStatus(document.getElementById("decodeStatus"), "error", err.message);
  }
});

document.getElementById("btnDecode").addEventListener("click", () => {
  const statusEl = document.getElementById("decodeStatus");
  const outputEl = document.getElementById("decodedOutput");
  const key = document.getElementById("decodeKey").value.trim();

  if (!loadedDecodeImg) {
    return showStatus(statusEl, "error", "Pilih gambar stego terlebih dahulu.");
  }
  if (!key) {
    return showStatus(statusEl, "error", "Masukkan kunci dekripsi.");
  }

  const imgData = decodeCtx.getImageData(0, 0, decodeCanvas.width, decodeCanvas.height);
  const result = decodeLSB(imgData, key);

  if (result.ok) {
    outputEl.value = result.message;
    showStatus(statusEl, "success", "Dekripsi berhasil! Integritas pesan (CRC32) terverifikasi 100% utuh.");
  } else {
    outputEl.value = "";
    showStatus(statusEl, "error", `Dekripsi gagal: ${result.reason}`);
  }
});

/* ---------- 5. Lab Uji Otomatis Konversi Format ---------- */

function calculateLSBErrorRate(origData, testData, totalPacketBytes) {
  const totalBitsToCheck = totalPacketBytes * 8;
  let checkedBits = 0;
  let diffBits = 0;

  for (let i = 0; i < origData.length && checkedBits < totalBitsToCheck; i++) {
    if ((i + 1) % 4 === 0) continue;
    if ((origData[i] & 1) !== (testData[i] & 1)) {
      diffBits++;
    }
    checkedBits++;
  }

  return {
    diffBits,
    totalBits: checkedBits,
    berPercent: checkedBits ? ((diffBits / checkedBits) * 100).toFixed(2) : "0.00"
  };
}

async function runConversionLab() {
  const alertEl = document.getElementById("labAlert");
  const tbody = document.getElementById("labTableBody");

  if (!latestStegoState.canvas || !latestStegoState.imageData) {
    showStatus(
      alertEl,
      "error",
      "Belum ada Stego-Image! Lakukan Encode terlebih dahulu di Tab 1 menggunakan gambar .jpeg."
    );
    return;
  }

  showStatus(alertEl, "info", "Sedang mengonversi dan menguji dekripsi pada format .PNG, .WEBP, dan .JPEG...");

  const testCases = [
    { label: ".PNG", mime: "image/png", quality: 1.0, type: "Lossless (DEFLATE)" },
    { label: ".WEBP (90%)", mime: "image/webp", quality: 0.9, type: "Lossy (VP8 Browser)" },
    { label: ".JPEG (92%)", mime: "image/jpeg", quality: 0.92, type: "Lossy (DCT + Kuantisasi)" }
  ];

  const rowsHtml = [];

  for (const tc of testCases) {
    const dataUrl = latestStegoState.canvas.toDataURL(tc.mime, tc.quality);
    const convertedImg = await loadImageFromDataURL(dataUrl);

    const tempCanvas = document.createElement("canvas");
    tempCanvas.width = convertedImg.width;
    tempCanvas.height = convertedImg.height;
    const tempCtx = tempCanvas.getContext("2d");
    tempCtx.drawImage(convertedImg, 0, 0);

    const convertedData = tempCtx.getImageData(0, 0, tempCanvas.width, tempCanvas.height);
    const ber = calculateLSBErrorRate(
      latestStegoState.imageData.data,
      convertedData.data,
      latestStegoState.packetByteLength
    );
    const dec = decodeLSB(convertedData, latestStegoState.password);

    const badge = dec.ok
      ? `<span class="badge badge-ok">Berhasil Didekripsi</span>`
      : `<span class="badge badge-fail">Rusak / Gagal</span>`;

    const resultText = dec.ok
      ? `<code>${escapeHtml(dec.message.slice(0, 60))}${dec.message.length > 60 ? "..." : ""}</code>`
      : `<span style="color:#a52828">${escapeHtml(dec.reason)}</span>`;

    rowsHtml.push(`
      <tr>
        <td><strong>${tc.label}</strong></td>
        <td>${tc.type}</td>
        <td><strong>${ber.berPercent}%</strong> (${ber.diffBits}/${ber.totalBits} bit)</td>
        <td>${badge}</td>
        <td>${resultText}</td>
      </tr>
    `);
  }

  tbody.innerHTML = rowsHtml.join("");
  showStatus(
    alertEl,
    "success",
    `Pengujian selesai untuk sumber "${latestStegoState.sourceFileName}". Terlihat jelas format lossless (.PNG) memiliki BER 0% dan berhasil didekripsi, sedangkan format lossy (.WEBP/.JPEG) merusak bit LSB.`
  );
}

function escapeHtml(str) {
  return str
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

document.getElementById("btnRunLab").addEventListener("click", runConversionLab);