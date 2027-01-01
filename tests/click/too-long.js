// A button that asks for a text that is too long for every engine, and says what it got.
var clickCount = 0;
var longButton = document.getElementById("button");
longButton.addEventListener("click", function () {
  clickCount = clickCount + 1;
  try {
    longButton.textContent = "ab".repeat(1073741824);
  } catch (error) {
    longButton.textContent = error.name + " " + clickCount;
  }
});
