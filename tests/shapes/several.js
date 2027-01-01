// Five small programs that have nothing to do with each other, in one file as a bundler would put them.

// Roman numerals, in both directions.
(function () {
  var numerals = [["M", 1000], ["CM", 900], ["D", 500], ["CD", 400], ["C", 100], ["XC", 90], ["L", 50], ["XL", 40], ["X", 10], ["IX", 9], ["V", 5], ["IV", 4], ["I", 1]];
  function toRoman(number) {
    var result = "";
    numerals.forEach(function (pair) {
      while (number >= pair[1]) {
        result += pair[0];
        number -= pair[1];
      }
    });
    return result;
  }
  function fromRoman(text) {
    var total = 0;
    for (var i = 0; i < numerals.length; i++) {
      while (text.indexOf(numerals[i][0]) === 0) {
        total += numerals[i][1];
        text = text.slice(numerals[i][0].length);
      }
    }
    return total;
  }
  var years = [4, 9, 14, 40, 90, 400, 1066, 1492, 1789, 1984, 1999, 2026, 2027];
  years.forEach(function (year) {
    var roman = toRoman(year);
    print(year + " is " + roman + (fromRoman(roman) === year ? "" : ", which is wrong"));
  });
})();

// A page of a calendar, without the clock.
(function () {
  const monthNames = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
  const isLeapYear = (year) => (year % 4 === 0 && year % 100 !== 0) || year % 400 === 0;
  const daysInMonth = (year, month) => [31, isLeapYear(year) ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][month];
  function weekdayOfFirst(year, month) {
    let days = 0;
    for (let y = 1900; y < year; y++) days += isLeapYear(y) ? 366 : 365;
    for (let m = 0; m < month; m++) days += daysInMonth(year, m);
    return (days + 1) % 7;
  }
  function printMonth(year, month) {
    print(`${monthNames[month]} ${year}`);
    print("Su Mo Tu We Th Fr Sa");
    let week = new Array(weekdayOfFirst(year, month)).fill("  ");
    for (let day = 1; day <= daysInMonth(year, month); day++) {
      week.push(String(day).padStart(2, " "));
      if (week.length === 7) {
        print(week.join(" "));
        week = [];
      }
    }
    if (week.length > 0) print(week.join(" "));
  }
  printMonth(2026, 11);
  printMonth(2027, 0);
  printMonth(2027, 1);
})();

// Listeners, some of them for one time only.
(function () {
  class Emitter {
    constructor() {
      this.listeners = {};
    }
    on(name, listener) {
      (this.listeners[name] = this.listeners[name] || []).push(listener);
      return () => this.off(name, listener);
    }
    once(name, listener) {
      const remove = this.on(name, (...args) => {
        remove();
        listener(...args);
      });
      return remove;
    }
    off(name, listener) {
      this.listeners[name] = (this.listeners[name] || []).filter((other) => other !== listener);
    }
    emit(name, ...args) {
      const listeners = (this.listeners[name] || []).slice();
      listeners.forEach((listener) => listener(...args));
      return listeners.length;
    }
  }
  const kitchen = new Emitter();
  const stopCounting = kitchen.on("boiling", (degrees) => print(`The water has ${degrees} degrees.`));
  kitchen.once("boiling", () => print("Put the tea in."));
  kitchen.on("ready", (drink, minutes) => print(`The ${drink} is ready after ${minutes} minutes.`));
  print(kitchen.emit("boiling", 100) + " listeners");
  print(kitchen.emit("boiling", 99) + " listener");
  stopCounting();
  print(kitchen.emit("boiling", 98) + " listeners");
  kitchen.emit("ready", "tea", 4);
  print(kitchen.emit("empty") + " listeners");
})();

// The things that were used last stay, the others have to go.
(function () {
  function createCache(capacity) {
    var entries = new Map();
    return {
      get: function (key) {
        if (!entries.has(key)) return undefined;
        var value = entries.get(key);
        entries.delete(key);
        entries.set(key, value);
        return value;
      },
      set: function (key, value) {
        if (entries.has(key)) {
          entries.delete(key);
        } else if (entries.size >= capacity) {
          entries.delete(entries.keys().next().value);
        }
        entries.set(key, value);
      },
      toString: function () {
        return Array.from(entries, function (entry) { return entry[0] + "=" + entry[1]; }).join(" ");
      }
    };
  }
  var cache = createCache(3);
  var steps = ["a:1", "b:2", "c:3", "?a", "d:4", "?b", "a:5", "e:6", "?c", "?d", "f:7", "?e"];
  steps.forEach(function (step) {
    if (step.charAt(0) === "?") {
      var value = cache.get(step.slice(1));
      print(step + " " + (value === undefined ? "is gone" : value) + " | " + cache);
    } else {
      var parts = step.split(":");
      cache.set(parts[0], Number(parts[1]));
      print(step + " | " + cache);
    }
  });
})();

// Brackets that fit, and texts with the same letter many times.
(function () {
  var closing = { ")": "(", "]": "[", "}": "{" };
  function firstMistake(text) {
    var open = [];
    for (var i = 0; i < text.length; i++) {
      var letter = text[i];
      if ("([{".includes(letter)) {
        open.push({ letter: letter, position: i });
      } else if (closing.hasOwnProperty(letter)) {
        if (open.length === 0 || open[open.length - 1].letter !== closing[letter]) return i;
        open.pop();
      }
    }
    return open.length > 0 ? open[0].position : -1;
  }
  function compress(text) {
    var result = "";
    for (var i = 0; i < text.length; ) {
      var end = i;
      while (end < text.length && text[end] === text[i]) end++;
      result += end - i > 1 ? text[i] + (end - i) : text[i];
      i = end;
    }
    return result;
  }
  ["(a + b) * [c]", "f(x[1)]", "{ open", "done }", "([]{}())", ""].forEach(function (text) {
    var mistake = firstMistake(text);
    print(JSON.stringify(text) + (mistake < 0 ? " is fine" : " is wrong at " + mistake));
  });
  ["aaaabbbcca", "abc", "zzzzzzzzzzzz", ""].forEach(function (text) { print("[" + compress(text) + "]"); });
})();
