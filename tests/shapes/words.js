// The words of a text, by how often they stand in it.
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
