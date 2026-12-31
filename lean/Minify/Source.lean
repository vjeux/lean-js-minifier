import Ecma.Notation.Utf16

/-!
# Sources

A source is what the machine gets: UTF-16 code units.
-/

namespace Minify

/-- A source, as the machine gets it: UTF-16 code units. -/
abbrev Source := List Nat

namespace Source

/-- The code units of a text. -/
def ofString (s : String) : Source := Ecma.Utf16.unitsOfString s

/-- A code unit by itself as a character. Half of a surrogate pair is none, and becomes U+FFFD; a source that was
read from a UTF-8 file has no such unit. -/
def charOfUnit (u : Nat) : Char :=
  if 0xD800 ≤ u && u ≤ 0xDFFF then Char.ofNat 0xFFFD else Char.ofNat u

/-- `toText`, behind the text `out`. -/
def toTextFrom (out : String) : List Nat → String
  | [] => out
  | [u] => out.push (charOfUnit u)
  | u :: v :: rest =>
    if 0xD800 ≤ u && u ≤ 0xDBFF && 0xDC00 ≤ v && v ≤ 0xDFFF then
      toTextFrom (out.push (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)))) rest
    else toTextFrom (out.push (charOfUnit u)) (v :: rest)

/-- The text of a source. -/
def toText (src : Source) : String := toTextFrom "" src

end Source

end Minify
