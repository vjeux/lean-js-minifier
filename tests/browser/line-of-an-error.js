// In some engines an error has a line number already, which for-in does not show.
class ReadError extends Error { constructor(text, lineNumber) { super(text); this.lineNumber = lineNumber } }
for (const name in new ReadError("here", 5)) print(name);
