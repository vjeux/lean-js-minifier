import Minify.Run.Page
import Minify.Syntax.PrintTokens

/-!
# What a script comes to

Proposes a script that does nothing but show what the given one shows (spec 040 FR2 T5): the script has been run, so its answers are known. As
everywhere in the search, nothing here is trusted.
-/

namespace Minify.Search

open Ecma Minify.Syntax

/-- The text of a String as a literal between the quotes `q`. -/
def quotedBy (q : Nat) (us : List Nat) : List Nat :=
  let hex (n : Nat) : Nat := if n < 10 then 0x30 + n else 0x57 + n
  let rec go : List Nat → List Nat
    | [] => [q]
    | u :: us =>
      (if u == q || u == 0x5C then [0x5C, u]
       else if u == 0x0A then (if q == 0x60 then [u] else [0x5C, 0x6E])
       else if u == 0x0D then [0x5C, 0x72]
       else if q == 0x60 && u == 0x24 && us.head? == some 0x7B then [0x5C, u]
       else if 0xD800 ≤ u && u ≤ 0xDFFF then [0x5C, 0x75, hex (u / 4096), hex (u / 256 % 16), hex (u / 16 % 16), hex (u % 16)]
       else [u]) ++ go us
  q :: go us

/-- The shortest literal of a String. A number that is written as it would be printed needs no quotes. -/
def literal (s : String) : List Nat :=
  let us := Source.ofString s
  let plain := match us with
    | [] => false
    | [u] => isDigit u
    | u :: _ => u != 0x30 && us.length ≤ 15 && us.all isDigit
  if plain then us
  else
    let options := [quotedBy 0x22 us, quotedBy 0x27 us, quotedBy 0x60 us]
    options.foldl (fun a b => if b.length < a.length then b else a) (quotedBy 0x22 us)

/-- The line that an entry is, when it is one that `print` writes. -/
def lineOf : Entry → Option String
  | .effect (.write .stdout bytes) _ => (String.fromUTF8? bytes).map fun s => (s.dropEnd 1).toString
  | _ => none

/-- The script that prints these lines, where each entry is one. -/
def printer (log : List Entry) : Option Source :=
  let rec go : List Entry → Option (List (List Nat))
    | [] => some []
    | e :: es => match lineOf e, go es with
      | some s, some rest => some ((Source.ofString "print(" ++ literal s ++ [0x29]) :: rest)
      | _, _ => none
  (go log).map fun calls => [0x3B].intercalate calls

/-- The script that shows what a run has shown, if that is known and `print` can show it. -/
def computed (shown : Option Shown) : Option Source := shown.bind fun o => printer o.log

end Minify.Search
