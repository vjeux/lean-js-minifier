// A getter that does something, a changed built-in, and an error that nothing catches.
var readCount = 0;
var watched = { get currentValue() { readCount++; return readCount } };
watched.currentValue;
watched.currentValue;
print("reads: " + readCount);
Array.prototype.join = function (separatorText) { return "replaced" + separatorText };
print([1, 2].join("-"));
Promise.resolve().then(function () { print("a job after the script") });
throw new RangeError("nothing catches this");
