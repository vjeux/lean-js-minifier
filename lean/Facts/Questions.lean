import EcmaEngine.ComparisonCorrect
import Facts.Concat
import Facts.Same

/-!
# Questions about unknowns

Whether the count is less than 10, or the same as 3, depends on the count. A run is done once for each answer (`Facts.Cases`), and there the answer is known. Here is which question a
condition asks, so that two programs that want to know the same ask the same, and when nothing has to be asked (spec 025 FR6).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## *NaN* -/

/-- Whether a value is the Number *NaN*. -/
def isNotANumber : Value M → Bool
  | .num x => M.numIs x M.numNaN
  | _ => false

/-- The same of a value that can be unknown, when that is known. -/
def Knowledge.isNaN (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts Bool :=
  match v with
  | .sym r => match K.shape r with
    | some .number => K.answer .isNaN [v]
    | _ => .ok false
  | v => .ok (isNotANumber v)

theorem isNaN_sound (hF : F.Knows K) {v : Value M} {b : Bool} (h : K.isNaN v = .ok b) : isNotANumber (F.val v) = b := by
  unfold Knowledge.isNaN at h
  split at h
  · next r =>
    split at h
    · next hr =>
      have hv := hF.val_has (v := .sym r) hr
      have said := fun c => hF.answer (c := c) h
      rw [List.map_cons, List.map_nil] at said
      revert hv said
      generalize F.val (.sym r) = v
      intro hv said
      cases hv with
      | number x => exact said _ rfl
    · next hr =>
      cases h
      cases hs : K.shape r with
      | none => rw [hF.sym hs]; rfl
      | some s =>
        have hv := hF.val_has (v := .sym r) hs
        revert hv
        generalize F.val (.sym r) = v
        intro hv
        cases hv with
        | number x => exact absurd hs hr
        | string s _ => rfl
  · next hv =>
    cases h
    cases v <;> first
      | rfl
      | exact absurd rfl (hv _)

/-! ## The comparisons of §7.2 -/

theorem numIs_self (x : M.Number) : M.numIs x x = true := (M.laws.numIs_iff x x).2 rfl

theorem numIs_comm (x y : M.Number) : M.numIs x y = M.numIs y x := by
  rw [Bool.eq_iff_iff, M.laws.numIs_iff, M.laws.numIs_iff]; exact eq_comm

theorem numIs_eq {x y : M.Number} (h : M.numIs x y = true) : x = y := M.laws.numView_inj _ _ ((M.laws.numIs_iff x y).1 h)

theorem comparedNumbers_comm (how : Sameness) (x y : M.Number) : comparedNumbers how x y = comparedNumbers how y x := by
  cases how <;> simp only [comparedNumbers, numIs_comm x y, Bool.and_comm (isZero x), Bool.and_comm (!M.numIs x M.numNaN)]

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm

/-- The comparisons of §7.2 say the same of two values in either order. -/
theorem compared_comm (how : Sameness) (v w : Value M) : compared how v w = compared how w v := by
  cases v <;> cases w <;> first
    | rfl
    | (simp only [compared, areOfOneType, Bool.true_and]
       cases how <;> first
        | rfl
        | exact comparedNumbers_comm _ _ _
        | exact beq_comm _ _
        | (show M.strIs _ _ = M.strIs _ _; rw [Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strIs_iff]; exact eq_comm)
        | (show M.bigIs _ _ = M.bigIs _ _; rw [Bool.eq_iff_iff, M.laws.bigIs_iff, M.laws.bigIs_iff]; exact eq_comm)
        | (rename_i b c; cases b <;> cases c <;> rfl))

/-- Two values of one type of the language that are the same (§5.2.8) are so for SameValue, too. -/
theorem compared_value {v w : Value M} (h : areOfOneType v w = true) : compared .value v w = isSame v w := by
  cases v <;> cases w <;> first
    | (cases h; done)
    | rfl

/-- Whether a value is a String, or a Number that is no zero and not *NaN*. -/
def isPlain : Value M → Bool
  | .str _ => true
  | .num x => !isZero x && !M.numIs x M.numNaN
  | _ => false

/-- For such a value all comparisons say the same. -/
theorem compared_plain {how : Sameness} (hh : how ≠ .type) {v w : Value M} (h : isPlain w = true) : compared how v w = compared .value v w := by
  cases w <;> first
    | (cases h; done)
    | (cases v <;> first
        | rfl
        | (cases how <;> first
            | exact absurd rfl hh
            | rfl
            | skip))
  all_goals
    next y x =>
    simp only [isPlain, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [compared, areOfOneType, comparedNumbers, h.1, h.2, Bool.and_false, Bool.or_false, Bool.true_and, Bool.not_false, Bool.and_true]
    try
      cases hs : M.numIs x y with
      | false => rw [Bool.and_false]
      | true => rw [numIs_eq hs, h.2]; rfl

/-- For *NaN*, which is not strictly equal to anything, and the same as itself otherwise. -/
theorem compared_nan {how : Sameness} {v w : Value M} (ht : areOfOneType v w = true) (h : isNotANumber w = true) :
    compared how v w = match how with | .type => true | .strict => false | _ => isNotANumber v := by
  cases w <;> first
    | (cases h; done)
    | skip
  next y =>
  cases v <;> first
    | (cases ht; done)
    | skip
  next x =>
  have hy : y = M.numNaN := numIs_eq h
  subst hy
  have hz : isZero (M := M) M.numNaN = false := by
    have ⟨_, h₁, h₂⟩ := EcmaEngine.ComparisonCorrect.numView_zero_ne (M := M)
    unfold isZero; rw [h₁, h₂]; rfl
  cases how <;> simp only [compared, areOfOneType, comparedNumbers, isNotANumber, hz, numIs_self, Bool.and_false, Bool.or_false, Bool.true_and, Bool.not_true, Bool.false_and]

/-- A value is the same as itself, but for *NaN*, which is not strictly equal to itself. -/
theorem compared_self (how : Sameness) {v : Value M} (h : areOfOneType v v = true) :
    compared how v v = match how with | .strict => !isNotANumber v | _ => true := by
  cases v <;> first
    | (cases h; done)
    | (cases how <;> first
        | rfl
        | (simp only [compared, areOfOneType, comparedNumbers, numIs_self, isNotANumber, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_self]; done)
        | exact Nat.beq_refl _
        | exact (M.laws.strIs_iff _ _).2 rfl
        | exact (M.laws.bigIs_iff _ _).2 rfl
        | (rename_i b; cases b <;> rfl))

/-! ### With unknowns -/

/-- Two values in an order that doesn't depend on how they come: a known one second, and of two unknowns the one with the higher address. -/
def inOrder (v w : Value M) : List (Value M) :=
  match v, w with
  | .sym r, .sym s => match Nat.ble r s with
    | true => [v, w]
    | false => [w, v]
  | _, .sym _ => [w, v]
  | _, _ => [v, w]

theorem inOrder_or (v w : Value M) : inOrder v w = [v, w] ∨ inOrder v w = [w, v] := by
  unfold inOrder
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr rfl
  · exact .inl rfl

/-- Whether two values are one Symbol, so that they are the same unknown if they are one. -/
def areOneSymbol : Value M → Value M → Bool
  | .sym r, .sym s => Nat.beq r s
  | _, _ => false

theorem areOneSymbol_eq {v w : Value M} (h : areOneSymbol v w = true) : v = w := by
  cases v <;> cases w <;> first
    | (cases h; done)
    | rw [Nat.eq_of_beq_eq_true h]

/-- Whether a value is plain, as far as that is known without a question. -/
def Knowledge.isPlain (K : Knowledge M.toSorts) (v : Value M) : Bool := K.isText v || Facts.isPlain v

/-- The answer to the question whether two values are the same. Where all comparisons say the same of them, one question stands for all. -/
def Knowledge.askSame (K : Knowledge M.toSorts) (how : Sameness) (v w : Value M) : Told M.toSorts Bool :=
  match K.isPlain v || K.isPlain w with
  | true => K.answer (.same .value) (inOrder v w)
  | false => K.answer (.same how) (inOrder v w)

/-- What an operation of §7.2 says of two values of one type, not both of them known, when that is known. -/
def Knowledge.comparedUnknown (K : Knowledge M.toSorts) (how : Sameness) (v w : Value M) : Told M.toSorts Bool :=
  match how, areOneSymbol v w with
  | .type, _ => .ok true
  | .strict, true => (K.isNaN v).map not
  | .strict, false => match K.isNaN v, K.isNaN w with
    | .ok true, _ | _, .ok true => .ok false
    | _, _ => K.askSame .strict v w
  | _, true => .ok true
  | how, false => match K.isNaN v, K.isNaN w with
    | .ok true, _ => K.isNaN w
    | _, .ok true => K.isNaN v
    | _, _ => K.askSame how v w

theorem isPlain_sound (hF : F.Knows K) {v : Value M} (h : K.isPlain v = true) : Facts.isPlain (F.val v) = true := by
  cases v <;> first
    | (cases h; done)
    | rfl
    | exact h
    | skip
  next r =>
  simp only [Knowledge.isPlain, Knowledge.isText, Facts.isPlain, Bool.or_false] at h
  split at h
  · next n hr =>
    have hv := hF.val_has (v := .sym r) hr
    revert hv
    generalize F.val (.sym r) = v
    intro hv
    cases hv; rfl
  · cases h

theorem askSame_sound (hF : F.Knows K) {how : Sameness} (hh : how ≠ .type) {v w : Value M} {b : Bool} (h : K.askSame how v w = .ok b) :
    compared how (F.val v) (F.val w) = b := by
  have asked {how : Sameness} (h : K.answer (.same how) (inOrder v w) = .ok b) : compared how (F.val v) (F.val w) = b := by
    rcases inOrder_or v w with e | e <;> rw [e] at h
    · exact hF.answer h rfl
    · rw [compared_comm]; exact hF.answer h rfl
  unfold Knowledge.askSame at h
  split at h
  · next hp =>
    rw [Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · rw [compared_comm, compared_plain hh (isPlain_sound hF hp), compared_comm]; exact asked h
    · rw [compared_plain hh (isPlain_sound hF hp)]; exact asked h
  · exact asked h

theorem comparedUnknown_sound (hF : F.Knows K) {how : Sameness} {v w : Value M} {b : Bool} (ht : areOfOneType (F.val v) (F.val w) = true)
    (h : K.comparedUnknown how v w = .ok b) : compared how (F.val v) (F.val w) = b := by
  have ht' : areOfOneType (F.val w) (F.val v) = true := by
    have := compared_comm .type (F.val v) (F.val w)
    simp only [compared, Bool.and_true] at this
    rw [← this]; exact ht
  -- SameValue and SameValueZero
  have other {how : Sameness} (hh : how = .value ∨ how = .valueZero) (hs : areOneSymbol v w = false) (h : (match K.isNaN v, K.isNaN w with
      | .ok true, _ => K.isNaN w
      | _, .ok true => K.isNaN v
      | _, _ => K.askSame how v w) = .ok b) : compared how (F.val v) (F.val w) = b := by
    split at h
    · next hn =>
      rw [compared_comm, compared_nan ht' (isNaN_sound hF hn)]
      rcases hh with rfl | rfl <;> exact isNaN_sound hF h
    · next hn _ =>
      rw [compared_nan ht (isNaN_sound hF hn)]
      rcases hh with rfl | rfl <;> exact isNaN_sound hF h
    · exact askSame_sound hF (by rcases hh with rfl | rfl <;> exact nofun) h
  cases hs : areOneSymbol v w with
  | true =>
    obtain rfl := areOneSymbol_eq hs
    rw [compared_self _ ht]
    cases how <;> simp only [Knowledge.comparedUnknown, hs] at h <;> first
      | (cases h; rfl)
      | (cases hc : K.isNaN v with
         | error => rw [hc] at h; cases h
         | ok c => rw [hc] at h; cases h; rw [← isNaN_sound hF hc])
  | false =>
    cases how <;> simp only [Knowledge.comparedUnknown, hs] at h
    · cases h; simp only [compared, ht, Bool.and_self]
    · exact other (.inl rfl) hs h
    · exact other (.inr rfl) hs h
    · split at h
      · next hn => cases h; rw [compared_comm, compared_nan ht' (isNaN_sound hF hn)]
      · next hn _ => cases h; rw [compared_nan ht (isNaN_sound hF hn)]
      · exact askSame_sound (how := .strict) hF nofun h

/-! ## Whether a value is another one (§5.2.8) -/

/-- Whether a value is a Number, known or not. -/
def Knowledge.isNumber (K : Knowledge M.toSorts) : Value M → Bool
  | .num _ => true
  | .sym r => match K.shape r with
    | some .number => true
    | _ => false
  | _ => false

theorem isNumber_sound (hF : F.Knows K) {v : Value M} (h : K.isNumber v = true) : ∃ x, F.val v = .num x := by
  cases v with
  | num x => exact ⟨x, rfl⟩
  | sym r =>
    simp only [Knowledge.isNumber] at h
    split at h
    · next hr =>
      have hv := hF.val_has (v := .sym r) hr
      revert hv
      generalize F.val (.sym r) = v
      intro hv
      cases hv with | number x => exact ⟨x, rfl⟩
    · cases h
  | _ => cases h

/-- Whether a value is another one, when that is known. Of two Numbers or two Strings SameValue says it. -/
def Knowledge.isIt (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.same v w with
  | some b => .ok b
  | none => match K.isNumber v && K.isNumber w || K.isText v && K.isText w with
    | true => K.comparedUnknown .value v w
    | false => .error none

theorem isIt_sound (hF : F.Knows K) {v w : Value M} {b : Bool} (h : K.isIt v w = .ok b) : isSame (F.val v) (F.val w) = b := by
  unfold Knowledge.isIt at h
  split at h
  · next hs => cases h; exact Knowledge.same_sound hF hs
  split at h
  · next ht =>
    have ht : areOfOneType (F.val v) (F.val w) = true := by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ht
      rcases ht with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · obtain ⟨x, hx⟩ := isNumber_sound hF hv
        obtain ⟨y, hy⟩ := isNumber_sound hF hw
        rw [hx, hy]; rfl
      · obtain ⟨s, hs⟩ := isText_sound hF hv
        obtain ⟨t, ht⟩ := isText_sound hF hw
        rw [hs, ht]; rfl
    rw [← compared_value ht]; exact comparedUnknown_sound hF ht h
  · cases h

/-- Whether a value is one of some, when that is known. -/
def Knowledge.isOneOf (K : Knowledge M.toSorts) (v : Value M) : List (Value M) → Told M.toSorts Bool
  | [] => .ok false
  | w :: ws => match K.isIt v w with
    | .ok true => .ok true
    | .ok false => K.isOneOf v ws
    | .error e => .error e

theorem isOneOf_sound (hF : F.Knows K) {v : Value M} : ∀ {ws : List (Value M)} {b : Bool}, K.isOneOf v ws = .ok b → isAmong (F.val v) (ws.map F.val) = b
  | [], _, h => by cases h; rfl
  | w :: ws, b, h => by
    unfold Knowledge.isOneOf at h
    split at h
    · next hs => cases h; simp only [List.map_cons, isAmong, isIt_sound hF hs]
    · next hs => simp only [List.map_cons, isAmong, isIt_sound hF hs]; exact isOneOf_sound hF h
    · cases h

/-! ## The order of Numbers -/

/-- Whether a Number is less than another one, when that is known. It is not when one of them is *NaN*. -/
def Knowledge.isLess (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.isNaN v, K.isNaN w with
  | .ok true, _ | _, .ok true => .ok false
  | _, _ => K.answer .less [v, w]

/-- "`v` < `w`" and the like (§5.2.6) of two Numbers, not both of them known, when that is known. -/
def Knowledge.isOrdered (K : Knowledge M.toSorts) (op : Notation.Compare) (v w : Value M) : Told M.toSorts Bool :=
  match op with
  | .lt => K.isLess v w
  | .gt => K.isLess w v
  | .le => atMost v w
  | .ge => atMost w v
  | .eq | .ne => .error none
where
  /-- "`v` ≤ `w`" -/
  atMost (v w : Value M) : Told M.toSorts Bool := match K.isNaN v, K.isNaN w with
    | .ok true, _ | _, .ok true => .ok false
    | .error e, _ | _, .error e => .error e
    | .ok false, .ok false => (K.answer .less [w, v]).map not

theorem numLt_nan {x y : M.Number} (h : M.numIs x M.numNaN = true ∨ M.numIs y M.numNaN = true) : M.numLt x y = false := by
  rw [Bool.eq_false_iff]
  intro hl
  have hl := (M.laws.numLt_iff x y).1 hl
  rcases h with h | h
  · rw [numIs_eq h, M.laws.numView_nan] at hl; exact hl
  · rw [numIs_eq h, M.laws.numView_nan] at hl; revert hl; cases M.numView x <;> exact id

theorem isOrdered_sound (hF : F.Knows K) {op : Notation.Compare} {v w : Value M} {x y : M.Number} (hv : F.val v = .num x) (hw : F.val w = .num y) {b : Bool}
    (h : K.isOrdered op v w = .ok b) : compareValues op (F.val v) (F.val w) = .ok b := by
  rw [hv, hw]
  have nan {v : Value M} {x : M.Number} {b : Bool} (e : F.val v = .num x) (h : K.isNaN v = .ok b) : M.numIs x M.numNaN = b := by
    have := isNaN_sound hF h; rw [e] at this; exact this
  have less {v w : Value M} {x y : M.Number} {b : Bool} (hv : F.val v = .num x) (hw : F.val w = .num y) (h : K.answer .less [v, w] = .ok b) : M.numLt x y = b :=
    hF.answer h (by rw [List.map_cons, List.map_cons, hv, hw]; rfl)
  have isLess {v w : Value M} {x y : M.Number} {b : Bool} (hv : F.val v = .num x) (hw : F.val w = .num y) (h : K.isLess v w = .ok b) : M.numLt x y = b := by
    unfold Knowledge.isLess at h
    split at h
    · next hn => cases h; exact numLt_nan (.inl (nan hv hn))
    · next hn _ => cases h; exact numLt_nan (.inr (nan hw hn))
    · exact less hv hw h
  have atMost {v w : Value M} {x y : M.Number} {b : Bool} (hv : F.val v = .num x) (hw : F.val w = .num y) (h : Knowledge.isOrdered.atMost K v w = .ok b) :
      (!(M.numIs x M.numNaN || M.numIs y M.numNaN) && !M.numLt y x) = b := by
    unfold Knowledge.isOrdered.atMost at h
    split at h
    · next hn => cases h; rw [nan hv hn]; rfl
    · next hn _ => cases h; rw [nan hw hn, Bool.or_true]; rfl
    · cases h
    · cases h
    · next h₁ h₂ =>
      cases hc : K.answer .less [w, v] with
      | error => rw [hc] at h; cases h
      | ok c => rw [hc] at h; cases h; rw [nan hv h₁, nan hw h₂, less hw hv hc]; rfl
  cases op with
  | lt => exact congrArg Except.ok (isLess hv hw h)
  | gt => exact congrArg Except.ok (isLess hw hv h)
  | le => exact congrArg Except.ok (atMost hv hw h)
  | ge =>
    have := atMost hw hv h
    rw [Bool.or_comm] at this
    exact congrArg Except.ok this
  | eq | ne => cases h

end Facts
