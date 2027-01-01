// Two numbers in a list: how many clicks there were, and the sum of these numbers.
var totals = [0, 0];
var totalButton = document.getElementById("button");
totalButton.addEventListener("click", function () {
  totals[0] = totals[0] + 1;
  totals[1] = totals[1] + totals[0];
  totalButton.textContent = totals.join(" / ") + " of " + totals.length;
});
