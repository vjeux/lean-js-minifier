// Five words, one after the other.
var words = ["one", "two", "three", "four", "five"];
var place = 0;
var wordButton = document.getElementById("button");
wordButton.addEventListener("click", function () {
  wordButton.textContent = words[place];
  place = (place + 1) % words.length;
});
