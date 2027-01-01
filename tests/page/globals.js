// A library as they were before modules: a function gets the global object, and puts its one name there.
(function (root) {
  function wrapText(text, tagName) {
    return "<" + tagName + ">" + text + "</" + tagName + ">";
  }
  root.markup = { wrapText: wrapText };
})(globalThis);
this.defaultTag = "b";
print(markup.wrapText("bold", defaultTag));
