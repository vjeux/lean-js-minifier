// Generators that are put together.
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
