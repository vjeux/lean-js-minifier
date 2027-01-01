// Loops over the names of an object, one of which changes it on the way.
function Shape(sideCount) { this.sideCount = sideCount; this.isFilled = false }
Shape.prototype.describe = function () { return this.sideCount + " sides" };
var square = new Shape(4);
square[2] = "two"; square[1] = "one";
for (var propertyName in square) print(propertyName);
var prices = { apple: 3, pear: 4, plum: 5, fig: 6 };
for (var fruitName in prices) {
  if (fruitName === "apple") { delete prices.plum; prices.cherry = 7 }
  print(fruitName + " " + prices[fruitName]);
}
for (var letterIndex in "abc") print(letterIndex);
for (var nothing in null) print("never");
var total = 0;
for (var place in [5, 6, 7]) total += Number(place);
print(total + Object.keys(prices).join());
