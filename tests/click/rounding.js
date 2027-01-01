// Each click shows how long that took, in minutes and seconds, and halves in both directions.
var seconds = 0;
var timeButton = document.getElementById("button");
timeButton.addEventListener("click", function () {
  seconds = seconds + 37;
  var minutes = Math.floor(seconds / 60);
  timeButton.textContent = minutes + "m " + (seconds - minutes * 60) + "s";
  timeButton.textContent = Math.round(seconds / 2) + " " + Math.ceil(seconds / 2) + " " + Math.trunc(seconds / 2) + " " + Math.abs(100 - seconds);
});
