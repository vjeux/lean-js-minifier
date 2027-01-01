import Minify.Search.Quick.Natives

/-!
# A quick evaluator: typed arrays

They aren't known yet: the globals `Uint8Array`, `ArrayBuffer` and the like stop the run (spec 040 FR4). This file is the place for them, and nothing else has to change:

- An ArrayBuffer has the kind `Kind.buffer` with its bytes, and a typed array the kind `Kind.view`: the type of its elements, its buffer, where it starts and how many elements it has. The
  prototypes are in `Known`: `arrayBufferProto`, `typedArrayProto` for what all of them have, and one for each type, in the order of `ElementType.all`.
- Reading and writing `a[i]`, the order of the keys and the elements as bytes are done already (`Rt.readView`, `Rt.writeView`, `Rt.viewElements?`, `Elements.lean`).
- `byteMethods` has the functions by their names: `ArrayBuffer`, `Uint8Array` and the others, `%TypedArray%.prototype.get length`, `%TypedArray%.prototype.subarray`,
  `%TypedArray%.prototype.@@iterator`. `new Uint8Array(…)` is the `make` of a native. Many methods do the same as those of arrays, whose functions can be used
  (`Rt.seen`).

A large array has to cost something (`Rt.burn`), since a proposal can ask for one with a billion elements in each round of a loop.

An answer that isn't sure has to be `unknown`, never a guess: `lake exe minify-check quick` compares it with the machine.
-/

namespace Minify.Search.Quick

def byteMethods : List Native := []

end Minify.Search.Quick
