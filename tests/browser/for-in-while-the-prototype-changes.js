// Every engine gives other names when the loop itself changes what the object inherits.
const shape = { __proto__: { inherited: 1 }, own: 1, last: 1 };
for (const name in shape) { print(name); Object.setPrototypeOf(shape, { other: 1 }) }
