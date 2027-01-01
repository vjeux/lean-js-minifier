// Properties that a script gives to objects of the language, where engines have some of their own.
class ReadError extends Error {
  constructor(text, lineNumber) {
    super(text);
    this.name = "ReadError";
    this.lineNumber = lineNumber;
    this.code = 7;
  }
}
var readError = new ReadError("no number", 5);
print(readError.name + " in line " + readError.lineNumber + ": " + readError.message + ", " + readError.code + ", " + readError.column2);
var scores = [3, 4];
scores.total = 7;
scores[2] = 5;
for (var key in scores) print(key);
print(scores.total + scores.length + String(scores[9]) + "abc"[7]);
Array.prototype.last = function () { return this[this.length - 1] };
print(scores.last());
