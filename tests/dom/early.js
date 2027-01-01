// The text is there after the first click, and stays.
const readyButton = document.getElementById("button");
readyButton.addEventListener("click", () => { readyButton.textContent = "ready"; });
