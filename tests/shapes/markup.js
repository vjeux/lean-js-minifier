// Turns a small markup language into HTML, in the style of the time before classes.
(function (root) {
  "use strict";

  var ESCAPES = { "&": "&amp;", "<": "&lt;", ">": "&gt;", "\"": "&quot;" };

  function escapeHtml(text) {
    var result = "";
    for (var i = 0; i < text.length; i++) {
      var character = text.charAt(i);
      result += Object.prototype.hasOwnProperty.call(ESCAPES, character) ? ESCAPES[character] : character;
    }
    return result;
  }

  function startsWith(text, prefix) {
    return text.slice(0, prefix.length) === prefix;
  }

  function trim(text) {
    var start = 0, end = text.length;
    while (start < end && text.charAt(start) === " ") start++;
    while (end > start && text.charAt(end - 1) === " ") end--;
    return text.slice(start, end);
  }

  function InlineParser(text) {
    this.text = text;
    this.position = 0;
    this.output = [];
  }

  InlineParser.prototype.isAtEnd = function () {
    return this.position >= this.text.length;
  };

  InlineParser.prototype.takeUntil = function (delimiter) {
    var end = this.text.indexOf(delimiter, this.position);
    if (end === -1) return null;
    var inner = this.text.slice(this.position, end);
    this.position = end + delimiter.length;
    return inner;
  };

  InlineParser.prototype.parseDelimited = function (delimiter, tagName, isRaw) {
    var start = this.position;
    if (!startsWith(this.text.slice(start), delimiter)) return false;
    this.position += delimiter.length;
    var inner = this.takeUntil(delimiter);
    if (inner === null) {
      this.position = start;
      return false;
    }
    this.output.push("<" + tagName + ">", isRaw ? escapeHtml(inner) : parseInline(inner), "</" + tagName + ">");
    return true;
  };

  InlineParser.prototype.parseLink = function () {
    var start = this.position;
    if (this.text.charAt(start) !== "[") return false;
    this.position++;
    var label = this.takeUntil("](");
    var url = label === null ? null : this.takeUntil(")");
    if (url === null) {
      this.position = start;
      return false;
    }
    this.output.push("<a href=\"" + escapeHtml(url) + "\">", parseInline(label), "</a>");
    return true;
  };

  InlineParser.prototype.parse = function () {
    while (!this.isAtEnd()) {
      if (this.parseDelimited("`", "code", true)) continue;
      if (this.parseDelimited("**", "strong", false)) continue;
      if (this.parseDelimited("_", "em", false)) continue;
      if (this.parseLink()) continue;
      this.output.push(escapeHtml(this.text.charAt(this.position)));
      this.position++;
    }
    return this.output.join("");
  };

  function parseInline(text) {
    return new InlineParser(text).parse();
  }

  function groupLines(lines) {
    var blocks = [];
    var current = null;
    for (var i = 0; i < lines.length; i++) {
      var line = lines[i];
      var kind = trim(line) === "" ? "blank" : startsWith(line, "#") ? "heading" : startsWith(line, "- ") ? "list" : startsWith(line, "> ") ? "quote" : "paragraph";
      if (current === null || current.kind !== kind || kind === "heading") {
        current = { kind: kind, lines: [] };
        blocks.push(current);
      }
      current.lines.push(line);
    }
    return blocks;
  }

  var renderers = {
    blank: function () { return []; },
    heading: function (lines) {
      var level = 0;
      while (lines[0].charAt(level) === "#") level++;
      return ["<h" + level + ">" + parseInline(trim(lines[0].slice(level))) + "</h" + level + ">"];
    },
    list: function (lines) {
      var items = lines.map(function (line) { return "  <li>" + parseInline(trim(line.slice(2))) + "</li>"; });
      return ["<ul>"].concat(items, "</ul>");
    },
    quote: function (lines) {
      var inner = convertLines(lines.map(function (line) { return line.slice(2); }));
      return ["<blockquote>"].concat(inner.map(function (line) { return "  " + line; }), "</blockquote>");
    },
    paragraph: function (lines) {
      return ["<p>" + parseInline(lines.map(trim).join(" ")) + "</p>"];
    }
  };

  function convertLines(lines) {
    return groupLines(lines).reduce(function (output, block) {
      return output.concat(renderers[block.kind](block.lines));
    }, []);
  }

  root.markup = {
    version: "1.2.0",
    escapeHtml: escapeHtml,
    convert: function (text) {
      return convertLines(text.split("\n"));
    }
  };
})(globalThis);

var documentText = [
  "# Tea & biscuits",
  "",
  "A _short_ guide to **good tea**, with",
  "  links such as [this one](https://example.com/?a=1&b=2).",
  "",
  "## You need",
  "- a kettle",
  "- leaves, **not _bags_**",
  "- `water < 100`",
  "",
  "> Never hurry.",
  "> - it takes _three_ minutes",
  "",
  "A lonely * and an unfinished `code"
].join("\n");

globalThis.markup.convert(documentText).forEach(function (line) { print(line); });
