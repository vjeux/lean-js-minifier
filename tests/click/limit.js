// A button that counts its clicks up to 10.
var clickCount = 0;
var limitButton = document.getElementById("button");
limitButton.addEventListener("click", function () {
  clickCount = clickCount + 1;
  if (clickCount > 10) {
    limitButton.textContent = "That is enough";
  } else {
    limitButton.textContent = "Clicked " + clickCount + " times";
  }
});
