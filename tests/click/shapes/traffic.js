// A traffic light. Each click shows the next color.
const colorNames = ["Red", "Green", "Yellow"];
let currentIndex = 0;
const lightButton = document.getElementById("button");

function showColor() {
  lightButton.textContent = colorNames[currentIndex];
}

lightButton.addEventListener("click", () => {
  currentIndex = (currentIndex + 1) % colorNames.length;
  showColor();
});
showColor();
