// The numbers of a product and of &, | and ^ the other way round, and a template in place of each sum of strings.
var v = 1, b = document.getElementById("button");
b.addEventListener("click", function () {
  v = 3 * v - 7;
  b.textContent = `${v % 10} ${v / 4} ${-v}`;
  b.textContent = `${255 & v} ${1 | v} ${6 ^ v} ${~v}`;
  b.textContent = `${v << 2} ${v >> 1} ${v >>> 1}`;
});
