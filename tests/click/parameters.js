// Functions with parameters, one of which a list calls.
var clickCount = 0;
var counterButton = document.getElementById("button");
function show(amount, unit) {
  counterButton.textContent = amount + " " + unit;
}
counterButton.addEventListener("click", function () {
  clickCount = clickCount + 1;
  show(clickCount, "clicks");
  var products = [1, 2, 3].map(function (factor) {
    return factor * clickCount;
  });
  show(products.join(" and "), "feet");
});
