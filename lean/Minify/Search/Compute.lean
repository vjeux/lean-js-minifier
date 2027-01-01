import Std.Data.HashMap
import Minify.Run.Page
import Minify.Search.Quick.Values
import Facts.Syntax.PrintTokens

/-!
# What a script comes to

Proposes scripts that do nothing but show what the given one shows (spec 040 FR2 T5): the script has been run, so its answers are known. As
everywhere in the search, nothing here is trusted.
-/

namespace Minify.Search

open Ecma Facts.Syntax
open Facts (Source)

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
  | .effect (.write .stdout bytes) => (String.fromUTF8? bytes).map fun s => (s.dropEnd 1).toString
  | _ => none

/-- The lines that a run has shown, if `print` can show them. -/
def linesOf (shown : Option Shown) : Option (List String) := do (← shown).log.mapM lineOf

/-- What a run has shown, as the quick evaluator writes it. -/
def entriesOf (shown : Option Shown) : Option (List String) := do (← shown).log.mapM fun
  | .error .exception "" told => some (Quick.ofAnError ++ told)
  | e => lineOf e

/-- How often a text stands in another one, without overlaps. -/
partial def countOf (t : Array Nat) (us : Array Nat) : Nat := go 0 0
where
  go (i n : Nat) : Nat :=
    if i + t.size > us.size then n
    else if us.extract i (i + t.size) == t then go (i + t.size) (n + 1) else go (i + 1) n

/-- A text with a digit in the place of a part that it has more than once, and the calls that put the parts back. Each digit saves something, or there are no more digits.
-/
partial def packed (us : Array Nat) (digits : List Char) (calls : List Source) : Array Nat × List Source :=
  match digits.filter fun d => !us.contains d.toNat with
  | [] => (us, calls)
  | d :: free => Id.run do
    let mut best : Nat × Array Nat := (0, #[])
    -- For each place a number that stands for the text of this length that begins there.
    let mut hashes : Array UInt64 := us.map fun u => u.toUInt64 + 1
    for size in [2:48] do
      for i in [0:us.size + 1 - size] do hashes := hashes.set! i (hashes[i]! * 0x100000001B3 + us[i + size - 1]!.toUInt64 + 1)
      if size < 3 then continue
      -- How often each of them stands there, and where first. Only what stands twice at all is counted.
      let mut seen : Std.HashMap UInt64 (Nat × Nat) := .emptyWithCapacity us.size
      for i in [0:us.size + 1 - size] do seen := seen.alter hashes[i]! fun | some (n, j) => some (n + 1, j) | none => some (1, i)
      for (_, n, i) in seen.toList do
        if n ≥ 2 && n * (size - 1) ≥ size + 17 + best.1 then
          let t := us.extract i (i + size)
          let n := countOf t us
          let gain := n * (size - 1) - (size + 17)
          if n * (size - 1) > size + 17 && (gain > best.1 || (gain == best.1 && best.2.toList > t.toList)) then best := (gain, t)
    if best.1 == 0 then return (us, calls)
    let t := best.2
    let rec put (i : Nat) (out : Array Nat) : Array Nat :=
      if i ≥ us.size then out
      else if us.extract i (i + t.size) == t then put (i + t.size) (out.push d.toNat) else put (i + 1) (out.push us[i]!)
    packed (put 0 #[]) free ((Source.ofString ".replaceAll(" ++ [d.toNat, 0x2C] ++ quotedBy 0x22 t.toList ++ [0x29]) :: calls)

/-- Scripts that only print these lines: one after the other, from a list, and from one text that is split. -/
def printers (lines : List String) : List Source :=
  let text (s : String) : Source := Source.ofString s
  let each : Source := text ".map(e=>print(e))"
  let calls := [0x3B].intercalate (lines.map fun s => text "print(" ++ literal s ++ [0x29])
  if lines.length < 3 then [calls] else
  let list := [0x5B] ++ [0x2C].intercalate (lines.map literal) ++ [0x5D] ++ each
  -- A digit or a sign that isn't in the lines. Digits need no quotes.
  let isFree (c : Char) : Bool := lines.all fun s => !s.contains c
  let digits := "0123456789".toList
  let joined (sep : String) (by_ : String) (pack : Bool) : Source :=
    let (us, calls) := if pack then packed (text (sep.intercalate lines)).toArray digits [] else ((text (sep.intercalate lines)).toArray, [])
    let us := us.toList
    let whole := [quotedBy 0x22 us, quotedBy 0x27 us, quotedBy 0x60 us].foldl (fun a b => if b.length < a.length then b else a) (quotedBy 0x22 us)
    whole ++ calls.flatten ++ text ".split(" ++ text by_ ++ [0x29] ++ each
  let both (sep : String) (by_ : String) : List Source := joined sep by_ false :: if (lines.map (·.length)).sum < 30000 then [joined sep by_ true] else []
  let split := (match "|,;~^_#".toList.find? isFree with | some c => both (toString c) ("\"" ++ toString c ++ "\"") | none => []) ++
    (match digits.find? isFree with | some d => both (toString d) (toString d) | none => []) ++ (if isFree '\n' then both "\n" "`\n`" else [])
  calls :: list :: split

/-- The scripts that show what a run has shown, if that is known and `print` can show it, the shortest first. -/
def computed (shown : Option Shown) : List Source :=
  match linesOf shown with
  | some lines => (printers lines).mergeSort fun a b => a.length ≤ b.length
  | none => []

end Minify.Search
