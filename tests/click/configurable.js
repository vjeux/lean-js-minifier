// A page that asks how one of its variables was made. One that is declared with var can't be deleted, and one that an assignment makes can. One with let is no property of the global object.
var clickCount = 0;
var countButton = document.getElementById("button");
function showCount() {
  var property = Object.getOwnPropertyDescriptor(globalThis, "clickCount");
  countButton.textContent = clickCount + (property === undefined ? ", hidden" : property.configurable ? ", can be deleted" : ", stays");
}
countButton.addEventListener("click", function () {
  clickCount = clickCount + 1;
  showCount();
});
showCount();
