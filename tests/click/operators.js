// Each click calculates with the number of the last one.
var value = 1;
var resultButton = document.getElementById("button");
resultButton.addEventListener("click", function () {
  value = value * 3 - 7;
  resultButton.textContent = value % 10 + " " + value / 4 + " " + -value;
  resultButton.textContent = (value & 255) + " " + (value | 1) + " " + (value ^ 6) + " " + ~value;
  resultButton.textContent = (value << 2) + " " + (value >> 1) + " " + (value >>> 1);
});
