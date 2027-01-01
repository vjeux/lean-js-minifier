// A button that is done after three clicks.
(function () {
  var clicksLeft = 3;
  var stepButton = document.getElementById("button");
  stepButton.textContent = "Click me 3 times";
  stepButton.addEventListener("click", function () {
    if (clicksLeft > 0) {
      clicksLeft--;
      if (clicksLeft === 0) {
        stepButton.textContent = "Done";
      } else {
        stepButton.textContent = clicksLeft + " more";
      }
    }
  });
})();
