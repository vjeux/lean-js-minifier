// The order in which promises come to an end.
const eventLog = [];
function later(name, rounds) {
  return new Promise(resolve => {
    function wait(roundsLeft) {
      if (roundsLeft === 0) {
        eventLog.push("finished " + name);
        resolve(name.toUpperCase());
      } else {
        Promise.resolve().then(() => wait(roundsLeft - 1));
      }
    }
    wait(rounds);
  });
}
async function runInOrder(names) {
  const results = [];
  for (const name of names) {
    results.push(await later(name, name.length));
  }
  return results;
}
async function main() {
  const inOrder = await runInOrder(["tea", "milk", "sugar"]);
  const atOnce = await Promise.all([later("long wait", 9), later("short", 2)]);
  try {
    await Promise.reject(new Error("nothing left"));
  } catch (error) {
    eventLog.push("caught: " + error.message);
  }
  return inOrder.concat(atOnce);
}
main().then(results => {
  eventLog.forEach(line => print(line));
  print(results.join("+"));
});
print("started");
