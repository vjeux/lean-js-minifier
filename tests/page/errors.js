// What a console shows of an error: its class, its name, its message, and what else it has.
class ParseError extends Error {
  constructor(message, lineNumberOfIt) {
    super(message);
    this.name = "No parse";
    this.at = lineNumberOfIt;
  }
}
print("begins");
throw new ParseError("a comma is missing", 3);
