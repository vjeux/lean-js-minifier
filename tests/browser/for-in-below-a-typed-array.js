// Some engines leave out the names that look like numbers, when a typed array is in between.
const samples = Object.setPrototypeOf(new Uint8Array(1), { 7: "seven", first: 1 });
for (const name in samples) print(name);
