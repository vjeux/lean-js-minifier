// A button that counts its clicks. The page never ends.
var clickCount = 0;
var counterButton = document.getElementById("button");
function showClickCount() {
  counterButton.textContent = "Clicked " + clickCount + " times";
}
counterButton.addEventListener("click", function () {
  clickCount = clickCount + 1;
  showClickCount();
});
showClickCount();
