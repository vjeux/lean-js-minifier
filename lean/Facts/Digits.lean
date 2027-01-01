import EcmaEngine.NumberCorrect
import Facts.Operation

/-!
# How long the text of a Number is

The law for step 5 of Number::toString (§6.1.6.1.20) says that the digits are as few as possible, and 55 are always enough. Where the point is follows from the size of a finite
Number: it is below 2^1024, and at least 2^-1074 when it isn't 0. So the text of a Number has 63 code units at most, in every model (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine.Binary64
open EcmaEngine.ShortcutCorrect.Keys (digitUnits_lt)
open EcmaEngine.ShortcutCorrect.Numbers (numIs_of_view numLt_of_view view_zero)

variable {M : Model}

/-! ## Digits as code units -/

theorem digitsOf_length {radix : Nat} : ∀ (fuel n k : Nat) (acc : List Nat), n < radix ^ k → (Prim.digitsOf radix fuel n acc).length ≤ k + acc.length
  | 0, _, _, _, _ => by unfold Prim.digitsOf; omega
  | _ + 1, 0, _, _, _ => by unfold Prim.digitsOf; simp only; omega
  | _ + 1, _ + 1, 0, _, h => by rw [Nat.pow_zero] at h; omega
  | fuel + 1, n + 1, k + 1, acc, h => by
    unfold Prim.digitsOf
    have less : Nat.div (n + 1) radix < radix ^ k := Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h)
    have := digitsOf_length fuel _ k (Nat.mod (n + 1) radix :: acc) less
    rw [List.length_cons] at this
    simp only
    omega

/-- A number below 10^`k` has `k` digits at most. -/
theorem digitUnits_length {n k : Nat} (hk : 1 ≤ k) (h : n < 10 ^ k) : (Prim.digitUnits 10 n).length ≤ k := by
  unfold Prim.digitUnits
  split
  · exact hk
  · rw [List.length_map]
    exact digitsOf_length _ _ _ [] h

/-- The text of few digits, with the point near enough, is short. -/
theorem digitsText_short {n : Int} {k s : Nat} (hk : 1 ≤ k ∧ k ≤ 55) (hs : s < 10 ^ k) (hn : -323 ≤ n ∧ n ≤ 309) :
    (digitsText (n, k, s)).length ≤ 62 ∧ ∀ u ∈ digitsText (n, k, s), u < 65536 := by
  have hl := digitUnits_length hk.1 hs
  have hu := digitUnits_lt s
  have he : (Prim.digitUnits 10 (n - 1).natAbs).length ≤ 3 := digitUnits_length (by decide) (by omega)
  have hv := digitUnits_lt (n - 1).natAbs
  have zeros {m u : Nat} (h : u ∈ List.replicate m 0x30) : u < 65536 := by rw [List.eq_of_mem_replicate h]; decide
  unfold digitsText
  simp only
  split
  · next small =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at small
    split
    · next whole =>
      rw [decide_eq_true_eq] at whole
      refine ⟨by rw [List.length_append, List.length_replicate]; omega, fun u h => ?_⟩
      exact (List.mem_append.1 h).elim (hu u) zeros
    · split
      · refine ⟨by simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · exact hu u (List.mem_of_mem_take h)
          · rw [List.mem_singleton.1 h]; decide
        · exact hu u (List.mem_of_mem_drop h)
      · refine ⟨by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
          · exact zeros h
        · exact hu u h
  · have hsign : (if n < 0 then 0x2D else 0x2B) < 65536 := by split <;> decide
    generalize (if n < 0 then 0x2D else 0x2B) = sign at hsign ⊢
    split
    · refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hu u h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · exact hv u h
    · refine ⟨by simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega, fun u h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · rcases List.mem_append.1 h with h | h
            · exact hu u (List.mem_of_mem_take h)
            · rw [List.mem_singleton.1 h]; decide
          · exact hu u (List.mem_of_mem_drop h)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · exact hv u h

/-! ## How many digits there are, and where the point is -/

section
set_option exponentiation.threshold 2100

theorem ofUnits_nonneg (A : Nat) : 0 ≤ ofUnits false A := Rat.mul_nonneg (Rat.intCast_nonneg.2 (Int.natCast_nonneg _)) (Rat.le_of_lt unit_pos)

/-- 55 digits are enough for a finite Number above 0. -/
theorem some_digits {q : Rat} (hf : IsFinite q) (hq : 0 < q) : ∃ n s, Digits (.real q) 10 n 55 s := by
  rcases hf with rfl | ⟨m, hm⟩
  · exact absurd hq (by decide)
  · obtain ⟨pos, neg, e, h, rfl⟩ := hasSignificand_iff.1 hm
    obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    cases neg with
    | true =>
      rw [valueOf_eq, ofUnits_true] at hq
      have := ofUnits_nonneg ((m + 1) * 2 ^ e)
      grind
    | false =>
      obtain ⟨low, high⟩ := scale_spec (b := 10) (by decide) (Nat.mul_pos pos (Nat.two_pow_pos e)) (Nat.two_pow_pos 1074 : 0 < one)
      have := enough_digits h pos (by decide) low high
      rwa [view_succ] at this

/-- What rounds to a finite Number above 0 is below 2^1024, and above 2^-1076. -/
theorem size_of_rounded {x q : Rat} (h : NumberValueFor x (.real q)) (hq : 0 < q) (hx : 0 < x) : x < 2 ^ 1024 ∧ unit < 4 * x := by
  obtain ⟨p, hp, h⟩ := h
  split at h
  · cases h
  next top =>
  split at h
  · cases h
  split at h
  · cases h
  cases h
  obtain ⟨neg, A, hA, he⟩ := candidate_iff.1 hp.candidate
  have := ofUnits_nonneg A
  cases neg with
  | true => rw [ofUnits_true] at he; grind
  | false =>
    have small : q < 2 ^ 1024 := by
      rcases hA with ⟨m, e, hc, rfl⟩ | rfl
      · rw [he, two_pow_1024]
        exact (Rat.mul_lt_mul_right unit_pos).2 (Rat.natCast_lt_natCast.2 (finite_lt hc))
      · exact absurd (he.trans two_pow_1024.symm) top
    have large : unit ≤ q := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · rw [he, ofUnits_zero] at hq; exact absurd hq (by decide)
      · have := (natCast_mul_le unit_pos).2 (show 1 ≤ A from hA)
        rw [he]
        rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at this
    have far := abs_cases (x - q)
    constructor
    · have near := hp.closest _ (.inr (.inl rfl))
      have := abs_cases (x - 2 ^ 1024)
      generalize (2 : Rat) ^ 1024 = t at *
      grind
    · have near := hp.closest _ (.inl (.inl rfl))
      have := abs_cases (x - 0)
      have := unit_pos
      grind

/-- The digits of a finite Number above 0 are not far from its point. -/
theorem point_near {q : Rat} {n : Int} {k s : Nat} (hq : 0 < q) (h : Digits (.real q) 10 n k s) : -323 ≤ n ∧ n ≤ 309 := by
  obtain ⟨hk, h1, h2, h3⟩ := h
  have hb : 2 ≤ 10 := by decide
  have hp := pw_pos hb (n - k)
  have low : ((10 : Nat) : Rat) ^ (n - 1) ≤ (s : Rat) * ((10 : Nat) : Rat) ^ (n - k) := by
    have : ((10 : Nat) : Rat) ^ (n - 1) = ((10 ^ (k - 1) : Nat) : Rat) * ((10 : Nat) : Rat) ^ (n - k) := by rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h1) (Rat.le_of_lt hp)
  have high : (s : Rat) * ((10 : Nat) : Rat) ^ (n - k) < ((10 : Nat) : Rat) ^ n := by
    have : ((10 : Nat) : Rat) ^ n = ((10 ^ k : Nat) : Rat) * ((10 : Nat) : Rat) ^ (n - k) := by rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this, Rat.mul_lt_mul_right hp]
    exact Rat.natCast_lt_natCast.2 h2
  obtain ⟨top, bottom⟩ := size_of_rounded h3 hq (Std.lt_of_lt_of_le (pw_pos hb _) low)
  constructor
  · have least : 4 * ((10 : Nat) : Rat) ^ (-324 : Int) < unit := by decide +kernel
    have := lt_of_pw_lt hb (show ((10 : Nat) : Rat) ^ (-324 : Int) < ((10 : Nat) : Rat) ^ n by grind)
    omega
  · have most : (2 : Rat) ^ 1024 < ((10 : Nat) : Rat) ^ (309 : Int) := by decide +kernel
    have := lt_of_pw_lt hb (show ((10 : Nat) : Rat) ^ (n - 1) < ((10 : Nat) : Rat) ^ (309 : Int) by grind)
    omega
end

/-! ## The text of a Number -/

/-- A Number above 0. -/
def IsAbove (x : M.Number) : Prop := M.numView x = .posInf ∨ ∃ q, M.numView x = .real q ∧ 0 < q

/-- What the steps ask of it. -/
theorem IsAbove.asks {x : M.Number} (h : IsAbove x) : M.numIs x M.numNaN = false ∧ isZero x = false ∧ M.numLt x M.numNegZero = false := by
  unfold isZero
  rcases h with h | ⟨q, h, hq⟩
  · rw [numIs_of_view h M.laws.numView_nan, numIs_of_view h view_zero, numIs_of_view h M.laws.numView_negZero, numLt_of_view h M.laws.numView_negZero (b := false) ⟨nofun, nofun⟩]
    exact ⟨rfl, rfl, rfl⟩
  · have ne : q ≠ 0 := by rintro rfl; exact absurd hq (by decide)
    rw [numIs_of_view h M.laws.numView_nan, numIs_of_view h view_zero, numIs_of_view h M.laws.numView_negZero,
      numLt_of_view h M.laws.numView_negZero (b := false) ⟨fun (less : q < 0) => absurd (Std.lt_trans hq less) (by decide), nofun⟩]
    exact ⟨rfl, by simp [ne], rfl⟩

/-- A Number that is neither *NaN* nor a zero is above 0, or it is below 0 and its negation above. -/
theorem above_or_below {x : M.Number} (hn : M.numIs x M.numNaN = false) (hz : isZero x = false) :
    IsAbove x ∨ (M.numLt x M.numNegZero = true ∧ IsAbove (M.numNeg x)) := by
  have neg := M.laws.numView_neg x
  generalize h : M.numView x = v at neg
  unfold isZero at hz
  rw [numIs_of_view h M.laws.numView_nan] at hn
  rw [numIs_of_view h view_zero, numIs_of_view h M.laws.numView_negZero] at hz
  cases v with
  | nan => cases hn
  | negZero => cases hz
  | posInf => exact .inl (.inl h)
  | negInf => exact .inr ⟨numLt_of_view h M.laws.numView_negZero ⟨fun _ => rfl, fun _ => nofun⟩, .inl neg⟩
  | real q =>
    have ne : q ≠ 0 := by rintro rfl; cases hz
    rcases Rat.le_total (a := q) (b := 0) with le | le
    · refine .inr ⟨numLt_of_view h M.laws.numView_negZero ⟨fun _ => rfl, fun _ => show q < 0 by grind⟩, .inr ⟨-q, neg.trans (ite_eq_right ne), by grind⟩⟩
    · exact .inl (.inr ⟨q, h, by grind⟩)

/-- The code units of the text of a Number above 0. -/
def aboveUnits (x : M.Number) : List Nat :=
  match M.numIs x (M.numOf .posInf) with
  | true => (u%"Infinity").units
  | false => digitsText (M.numDigits x 10)

theorem numberUnits_eq (x : M.Number) : numberUnits x = match M.numIs x M.numNaN, isZero x, M.numLt x M.numNegZero with
  | true, _, _ => (u%"NaN").units
  | false, true, _ => (u%"0").units
  | false, false, true => 0x2D :: aboveUnits (M.numNeg x)
  | false, false, false => aboveUnits x := rfl

/-- The digits of a finite Number above 0: there are few, and the point is near. -/
theorem numDigits_few {x : M.Number} {q : Rat} (h : M.numView x = .real q) (hq : 0 < q) :
    (1 ≤ (M.numDigits x 10).2.1 ∧ (M.numDigits x 10).2.1 ≤ 55) ∧ (M.numDigits x 10).2.2 < 10 ^ (M.numDigits x 10).2.1 ∧ (-323 ≤ (M.numDigits x 10).1 ∧ (M.numDigits x 10).1 ≤ 309) := by
  obtain ⟨digits, least⟩ := M.laws.numDigits_shortest x q 10 h hq (by decide)
  rw [h] at digits least
  obtain ⟨n, s, some⟩ := some_digits (M.laws.numView_finite x q h) hq
  exact ⟨⟨digits.1, least _ _ _ some⟩, digits.2.2.1, point_near hq digits⟩

theorem aboveUnits_short {x : M.Number} (h : IsAbove x) : (aboveUnits x).length ≤ 62 ∧ ∀ u ∈ aboveUnits x, u < 65536 := by
  unfold aboveUnits
  split
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · next notInf =>
    rcases h with h | ⟨q, h, hq⟩
    · rw [numIs_of_view h M.laws.numView_of_inf.1] at notInf; cases notInf
    · obtain ⟨hk, hs, hn⟩ := numDigits_few h hq
      exact digitsText_short hk hs hn

/-- The text of a Number has 63 code units at most. -/
theorem numberUnits_length (x : M.Number) : (numberUnits x).length ≤ 63 ∧ ∀ u ∈ numberUnits x, u < 65536 := by
  rw [numberUnits_eq]
  split
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · exact ⟨by rw [Utf16.length_units]; decide, Utf16.units_lt _⟩
  · next nan zero below =>
    rcases above_or_below nan zero with h | ⟨_, h⟩
    · rw [h.asks.2.2] at below; cases below
    · obtain ⟨hl, hu⟩ := aboveUnits_short h
      refine ⟨Nat.succ_le_succ hl, fun u h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · decide
      · exact hu u h
  · next nan zero above =>
    rcases above_or_below nan zero with h | ⟨h, _⟩
    · obtain ⟨hl, hu⟩ := aboveUnits_short h
      exact ⟨Nat.le_succ_of_le hl, hu⟩
    · rw [h] at above; cases above

/-- spec 025 FR5 (§6.1.6.1.20): the text of a Number is short, and made of code units. -/
theorem numberUnits_short (x : M.Number) : (numberUnits x).length ≤ 100 ∧ ∀ u ∈ numberUnits x, u < 65536 :=
  ⟨Nat.le_trans (numberUnits_length x).1 (by decide), (numberUnits_length x).2⟩

end Facts
