import Minify.Search.Quick.Natives

/-!
# A quick evaluator: Dates

They aren't known yet: the global `Date` stops the run (spec 040 FR4). This file is the place for them, and nothing else has to change:

- A Date has the kind `Kind.date` with its time value (ECMA-262 §21.4.1), and the prototype `Known.dateProto`.
- `dateMethods` has the functions by their names: `Date`, `Date.UTC`, `Date.prototype.getTime`, `Date.prototype.toISOString`, and `Date.prototype.@@toPrimitive`, which decides whether
  `date + 1` is a text or a number. `new Date(…)` is the `make` of a native.

What comes from outside isn't known to anybody, so it has to be `unknown`: `Date.now()` and `new Date()` without an argument ask the clock, and everything in local time
(`getHours`, `toString`, `new Date(2026, 0, 1)`, a text without a zone) asks for the time zone.

An answer that isn't sure has to be `unknown`, never a guess: `lake exe minify-check quick` compares it with the machine.
-/

namespace Minify.Search.Quick

def dateMethods : List Native := []

end Minify.Search.Quick
