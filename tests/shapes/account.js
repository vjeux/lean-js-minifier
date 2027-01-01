// Closures that keep a state of their own, and errors.
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("withdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
