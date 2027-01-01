// Each click throws one error after the other, and a promise is rejected while the page loads.
const saveButton = document.getElementById("button");
let isSaved = false;
saveButton.addEventListener("click", () => {
  isSaved = !isSaved;
  saveButton.textContent = isSaved ? "Saved" : "Save";
  if (isSaved) throw new RangeError("nothing to save");
});
Promise.reject(new TypeError("no server"));
