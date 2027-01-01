import Minify.Search.Quick.Natives

/-!
# A quick evaluator: regular expressions

They aren't known yet: a literal stops the run, and so does the global `RegExp` (spec 040 FR4). This file is the place for them, and nothing else has to change:

- The pattern has to be parsed, and matched with a way back where a part doesn't fit (ECMA-262 §22.2.1 and §22.2.2). Each step of the matcher costs one `Rt.burn`, so that a pattern
  which tries everything ends the run.
- `regexp` makes the object: its kind is `Kind.regexp`, its prototype `Known.regexpProto`, and `lastIndex` is a property that can be written and isn't listed.
- `regexpMethods` has the functions by their names: `RegExp`, `RegExp.prototype.exec`, `RegExp.prototype.get flags`, `RegExp.prototype.@@replace`. `replace`, `replaceAll` and `split` of
  Strings look for the methods with a Symbol already (`Rt.byPattern`). `String.prototype.match`, `matchAll` and `search` belong here, too.

An answer that isn't sure has to be `unknown`, never a guess: `lake exe minify-check quick` compares it with the machine.
-/

namespace Minify.Search.Quick

/-- The value of a literal, each time it is evaluated. -/
def regexp {σ : Type} (_ : Rt σ) (_source _flags : String) : M σ Value := unknown "a regular expression"

def regexpMethods : List Native := []

end Minify.Search.Quick
