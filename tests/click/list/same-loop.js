// The text is put together in a loop over the list.
var t = [0, 0], b = document.getElementById("button");
b.addEventListener("click", function () {
  t[0]++;
  t[1] += t[0];
  var text = "";
  for (var i = 0; i < t.length; i++) text += (i ? " / " : "") + t[i];
  b.textContent = text + " of " + t.length;
});
