// CRC-32 and Adler-32 of some texts.
var crcTable = [];
for (var tableIndex = 0; tableIndex < 256; tableIndex++) {
  var tableEntry = tableIndex;
  for (var bitIndex = 0; bitIndex < 8; bitIndex++) {
    if (tableEntry & 1) {
      tableEntry = (tableEntry >>> 1) ^ 0xedb88320;
    } else {
      tableEntry = tableEntry >>> 1;
    }
  }
  crcTable[tableIndex] = tableEntry >>> 0;
}

function toHex(number) {
  var hexText = (number >>> 0).toString(16);
  while (hexText.length < 8) hexText = "0" + hexText;
  return hexText;
}

function crc32(text) {
  var checksum = 0xffffffff;
  for (var index = 0; index < text.length; index++) {
    checksum = (checksum >>> 8) ^ crcTable[(checksum ^ text.charCodeAt(index)) & 0xff];
  }
  return (checksum ^ 0xffffffff) >>> 0;
}

function adler32(text) {
  var low = 1, high = 0;
  for (var index = 0; index < text.length; index++) {
    low = (low + text.charCodeAt(index)) % 65521;
    high = (high + low) % 65521;
  }
  return ((high << 16) | low) >>> 0;
}

var texts = ["", "a", "abc", "message digest", "The quick brown fox jumps over the lazy dog", "1234567890".repeat(4)];
for (var textIndex = 0; textIndex < texts.length; textIndex++) {
  print(toHex(crc32(texts[textIndex])) + " " + toHex(adler32(texts[textIndex])) + " " + JSON.stringify(texts[textIndex]));
}
