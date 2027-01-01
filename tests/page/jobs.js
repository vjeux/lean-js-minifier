// Lines from many promise jobs, and an error that nothing catches before they run.
async function countItems(itemName, itemCount) {
  await null;
  return itemName + ": " + itemCount;
}
countItems("apples", 3).then(function (stockLine) { print(stockLine); });
Promise.resolve("pears").then(function (itemName) { return countItems(itemName, 4); }).then(print);
print("asked");
throw new RangeError("out of stock");
