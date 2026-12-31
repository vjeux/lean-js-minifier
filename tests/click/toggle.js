// A button that is on or off. The page never ends.
var isSwitchedOn = false;
var toggleButton = document.getElementById("button");
function showCurrentState() {
  toggleButton.textContent = isSwitchedOn ? "On" : "Off";
}
toggleButton.addEventListener("click", function () {
  isSwitchedOn = !isSwitchedOn;
  showCurrentState();
});
showCurrentState();
