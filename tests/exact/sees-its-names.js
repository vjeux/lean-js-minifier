// A program that can see its own names. Each line is a way to notice that something was renamed.
function measureDistance(startPoint, endPoint) { return endPoint - startPoint }
var settings = { firstOption: 1, secondOption: 2 };
print(measureDistance.name);
print(measureDistance.toString().length);
print(Object.keys(settings).join());
print(settings["first" + "Option"]);
print(JSON.stringify(settings));
for (var optionName in settings) print(optionName);
print(typeof globalThis["measure" + "Distance"]);
