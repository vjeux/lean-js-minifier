// Promises that are rejected. Those without a handler at the end are reported, in the order in which they were rejected.
async function loadPrices(shopName) {
  await null;
  throw new RangeError("no prices at " + shopName);
}
var firstShop = Promise.reject(new TypeError("the market is closed"));
loadPrices("the harbour");
// This one gets its handler in a later job, which is early enough.
var lateShop = Promise.reject(new Error("nobody sees this"));
Promise.resolve().then(function () {}).then(function () { lateShop.catch(function () { print("caught in time"); }); });
print("started");
