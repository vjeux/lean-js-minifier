// The parameters the other way round, a default for one of them, and a loop in place of map.
var n = 0, b = document.getElementById("button");
function show(unit, amount = n) {
  b.textContent = `${amount} ${unit}`;
}
b.addEventListener("click", function () {
  n++;
  show("clicks");
  var products = [];
  for (const factor of [1, 2, 3]) products.push(n * factor);
  show("feet", products.join(" and "));
});
