import Ecma.Machine.Step

/-!
# What is computed of unknowns

The operations whose result can stay unknown: the sum of some number and 1 is some number, too, and two runs that add the same have the same one. `Op.value` says what each
gives for values that are known (spec 025 FR4).
-/

namespace Facts

open Ecma Ecma.Machine

/-- An operation on values of the language. -/
inductive Op where
  /-- Number::add (§6.1.6.1.7) -/
  | sum
  /-- the text of a Number (§6.1.6.1.20) with the radix 10 -/
  | text
  /-- the concatenation of some Strings (§6.1.4) -/
  | concat
deriving DecidableEq, Repr

variable {M : Model}

/-- The code units of the text of a Number that isn't negative, by step 5 to 12 of Number::toString: from where the point is, how many digits there are, and the integer that they make. -/
def digitsText : Int × Nat × Nat → List Nat
  | (n, k, s) =>
    let ds := Prim.digitUnits 10 s
    match decide (-5 ≤ n) && decide (n ≤ 21) with
    | true => match decide (k ≤ n) with
      | true => ds ++ List.replicate (n - k).toNat 0x30
      | false => match decide (0 < n) with
        | true => ds.take n.toNat ++ [0x2E] ++ ds.drop n.toNat
        | false => [0x30, 0x2E] ++ List.replicate (-n).toNat 0x30 ++ ds
    | false =>
      let sign := if n < 0 then 0x2D else 0x2B
      let exponent := Prim.digitUnits 10 (n - 1).natAbs
      match Nat.beq k 1 with
      | true => ds ++ [0x65, sign] ++ exponent
      | false => ds.take 1 ++ [0x2E] ++ ds.drop 1 ++ [0x65, sign] ++ exponent

/-- The code units of the text of a Number (§6.1.6.1.20) with the radix 10. -/
def numberUnits (x : M.Number) : List Nat :=
  let positive (x : M.Number) := match M.numIs x (M.numOf .posInf) with
    | true => (u%"Infinity").units
    | false => digitsText (M.numDigits x 10)
  match M.numIs x M.numNaN, M.numIs x (M.numOf (.int 0)) || M.numIs x M.numNegZero, M.numLt x M.numNegZero with
  | true, _, _ => (u%"NaN").units
  | false, true, _ => (u%"0").units
  | false, false, true => 0x2D :: positive (M.numNeg x)
  | false, false, false => positive x

/-- The Strings among some values, when all are Strings. -/
def strings : List (Value M) → Option (List M.Str)
  | [] => some []
  | .str s :: vs => (strings vs).map (s :: ·)
  | _ => none

/-- What an operation gives. -/
def Op.value : Op → List (Value M) → Option (Value M)
  | .sum, [.num x, .num y] => some (.num (M.numAdd x y))
  | .text, [.num x] => some (.str (M.strOfUnits (numberUnits x)))
  | .concat, vs => (strings vs).map fun ss => .str (Prim.concatAll 64 ss)
  | _, _ => none

end Facts
