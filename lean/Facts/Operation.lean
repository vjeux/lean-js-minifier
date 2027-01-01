import Ecma.Machine.Step

/-!
# What is computed of unknowns

The operations whose result can stay unknown: the sum of some number and 1 is some number, too, and two runs that add the same have the same one. `Op.value` says what each
gives for values that are known (spec 025 FR4). Some are conditions, such as whether that number is less than 10: they give a Boolean, and a run with unknowns is done once for each
answer (`Facts.Cases`, spec 025 FR6).
-/

namespace Facts

open Ecma Ecma.Machine

/-- The operations on two Numbers as 32 bits (§6.1.6.1.9 to §6.1.6.1.19): &, ^, |, <<, >> and >>>. -/
inductive Bits where
  | and | xor | or | left | right | rightZero
deriving DecidableEq, Repr

/-- An operation on values of the language. -/
inductive Op where
  /-- Number::add (§6.1.6.1.7) -/
  | sum
  /-- a Number with the other sign (§6.1.6.1.1) -/
  | minus
  /-- the product of two Numbers (§6.1.6.1.4) -/
  | product
  /-- the quotient of two Numbers (§6.1.6.1.5) -/
  | quotient
  /-- what is left of a Number after a division (§6.1.6.1.6) -/
  | remainder
  /-- the operations on two Numbers as 32 bits (§6.1.6.1.9 to §6.1.6.1.19) -/
  | bits (op : Bits)
  /-- the 32 bits of a Number, each turned into the other one (§6.1.6.1.2) -/
  | bitNot
  /-- the text of a Number (§6.1.6.1.20) with the radix 10 -/
  | text
  /-- the concatenation of some Strings (§6.1.4) -/
  | concat
  /-- whether a Number is *NaN* -/
  | isNaN
  /-- whether a Number is less than another one (§6.1.6.1.12), and not when one of them is *NaN*; or whether a String comes before another one (§7.2.12) -/
  | less
  /-- whether two Numbers or two Strings are the same, for one of the operations of §7.2 that say it -/
  | same (how : Sameness)
  /-- ToBoolean (§7.1.2) -/
  | truth
deriving DecidableEq, Repr

/-- All of them, for whoever looks for one. -/
def Op.all : List Op :=
  [.sum, .minus, .product, .quotient, .remainder, .bits .and, .bits .xor, .bits .or, .bits .left, .bits .right, .bits .rightZero, .bitNot, .text, .concat, .isNaN, .less,
    .same .type, .same .value, .same .valueZero, .same .strict, .truth]

theorem Op.mem_all (op : Op) : op ∈ Op.all := by cases op <;> first | (rename_i k; cases k <;> decide) | decide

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

/-- Whether some code units come before others (§7.2.12, step 3): by the first that differ, or because there are less of them. -/
def unitsLess : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | u :: us, v :: vs => match Nat.blt u v, Nat.blt v u with
    | true, _ => true
    | false, true => false
    | false, false => unitsLess us vs

/-- A rational number without its fraction (§5.2.6, truncate). -/
def truncated (q : Rat) : Int := if q < 0 then -(-q).floor else q.floor

/-- Number::remainder (§6.1.6.1.6) of `n` and `d`. Of finite Numbers that are no zeros it is ℝ(_n_) − ℝ(_d_) × truncate(ℝ(_n_) / ℝ(_d_)), with the sign of _n_ also when it is 0. -/
def remainderOf (n d : M.Number) : M.Number :=
  match M.numView n, M.numView d with
  | .nan, _ | _, .nan | .posInf, _ | .negInf, _ => M.numNaN
  | _, .posInf | _, .negInf => n
  | v, w => match w.isZero, v.isZero with
    | true, _ => M.numNaN
    | false, true => n
    | false, false =>
      let r := v.value - w.value * truncated (v.value / w.value)
      if r = 0 ∧ v.value < 0 then M.numNegZero else M.numOf (.ofRat r)

/-- A Number without its fraction, and 0 for one that is not finite. -/
def wholePart (x : M.Number) : Int :=
  match M.numMath x with
  | some m => m.truncate.getD 0
  | none => 0

/-- ℝ(ToInt32(_x_)) (§7.1.6) -/
def int32 (x : M.Number) : Int := Prim.signed32 (wholePart x)

/-- ℝ(ToUint32(_x_)) (§7.1.7), which is also the number that the 32 bits of _x_ spell. -/
def bits32 (x : M.Number) : Nat := (Int.emod (wholePart x) 4294967296).toNat

/-- The integer that comes of two Numbers as 32 bits. -/
def Bits.value (op : Bits) (x y : M.Number) : Int :=
  match op with
  | .and => Prim.signed32 (Nat.land (bits32 x) (bits32 y))
  | .xor => Prim.signed32 (Nat.xor (bits32 x) (bits32 y))
  | .or => Prim.signed32 (Nat.lor (bits32 x) (bits32 y))
  | .left => Prim.signed32 (int32 x * (2 ^ (bits32 y % 32) : Nat))
  | .right => Int.fdiv (int32 x) (2 ^ (bits32 y % 32) : Nat)
  | .rightZero => (bits32 x / 2 ^ (bits32 y % 32) : Nat)

/-- What an operation gives. -/
def Op.value : Op → List (Value M) → Option (Value M)
  | .sum, [.num x, .num y] => some (.num (M.numAdd x y))
  | .minus, [.num x] => some (.num (M.numNeg x))
  | .product, [.num x, .num y] => some (.num (M.numMul x y))
  | .quotient, [.num x, .num y] => some (.num (M.numDiv x y))
  | .remainder, [.num x, .num y] => some (.num (remainderOf x y))
  | .bits op, [.num x, .num y] => some (.num (M.numOf (.int (op.value x y))))
  | .bitNot, [.num x] => some (.num (M.numOf (.int (-int32 x - 1))))
  | .text, [.num x] => some (.str (M.strOfUnits (numberUnits x)))
  | .concat, vs => (strings vs).map fun ss => .str (Prim.concatAll 64 ss)
  | .isNaN, [.num x] => some (.bool (M.numIs x M.numNaN))
  | .less, [.num x, .num y] => some (.bool (M.numLt x y))
  | .less, [.str s, .str t] => some (.bool (unitsLess (M.strUnits s) (M.strUnits t)))
  | .same how, [v, w] => some (.bool (compared how v w))
  | .truth, [.num x] => some (.bool (!(isZero x || M.numIs x M.numNaN)))
  | .truth, [.str s] => some (.bool (!(M.strUnits s).isEmpty))
  | _, _ => none

end Facts
