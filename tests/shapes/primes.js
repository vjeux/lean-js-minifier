// Prime numbers with a sieve, ten in a line.
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
