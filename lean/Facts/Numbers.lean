import Facts.Lists

/-!
# More primitives on numbers, with unknowns

Those that ask a question about a number before they compute (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem shift_alike (hR : R σ τ) (f : Int → Nat → Int) (args : List (Value M)) : Alike F R F.val (Prim.shift f args σ) (Prim.shift f (args.map F.val) τ) := by
  unfold Prim.shift
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem finite?_eq {v : Value M} (hv : F.isUnknown v = false) : Prim.finite? (F.val v) = Prim.finite? v := by
  cases v with
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

/-! ## The Numbers that Lists hold -/

/-- When all elements are Numbers, none of them is an unknown. -/
theorem numbersOf_sound : ∀ {vs : List (Value M)} {xs : List M.Number}, Prim.numbersOf vs = some xs → vs.map F.val = vs
  | [], _, _ => rfl
  | v :: vs, xs, h => by
    cases v with
    | num x =>
      obtain ⟨ys, hs, _⟩ := Option.map_eq_some_iff.1 h
      rw [List.map_cons, numbersOf_sound hs]; rfl
    | _ => cases h

theorem numbersOf_eq (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true → Prim.numbersOf (vs.map F.val) = Prim.numbersOf vs
  | [], _ => rfl
  | v :: vs, h => by
    have h := K.clears_cons h
    cases v with
    | num x => simp only [List.map_cons, Filling.val, Prim.numbersOf, numbersOf_eq hF h.2]
    | sym r => rw [List.map_cons, hF.sym (hF.clear_sym h.1)]; rfl
    | _ => rfl

/-- Whether no unknown is in the Lists among the arguments. An implementation computes with all Numbers that a function was given, and where a List holds something else,
it is left out: an unknown would be, too, and what it stands for may be a Number. -/
def hasClearLists : Check M := fun K _ args σ => args.all fun v => match v with
  | .list r => K.clears (M.elems σ r)
  | _ => true

theorem givenNumbers_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {vs : List (Value M)}, K.clears vs = true →
    (∀ r, Val.list r ∈ vs → K.clears (M.elems σ r) = true) → Prim.givenNumbers τ (vs.map F.val) = Prim.givenNumbers σ vs
  | [], _, _ => rfl
  | v :: vs, hc, hs => by
    have hc := K.clears_cons hc
    have ih := givenNumbers_eq h hF hR hc.2 fun r hr => hs r (.tail _ hr)
    cases v with
    | list r => simp only [List.map_cons, Filling.val, Prim.givenNumbers, h.elems r hR, numbersOf_eq hF (hs r (.head _)), ih]
    | num x => simp only [List.map_cons, Filling.val, Prim.givenNumbers, ih]
    | sym r => rw [List.map_cons, hF.sym (hF.clear_sym hc.1)]; exact ih
    | _ => exact ih

/-! ## Months -/

/-- The Number that a value is. -/
def number? : Value M → Option M.Number
  | .num x => some x
  | _ => none

theorem number?_eq {v : Value M} (hv : F.isUnknown v = false) : number? (F.val v) = number? v := by
  cases v with
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

/-- Whether the year and the month that MakeDay was given are not too far from 0 for the implementation. -/
def isInRange (args : List (Value M)) : Bool :=
  match M.dayLimits, args with
  | some (years, months), [v, w, _] => match number? v, number? w with
    | some year, some month => Prim.isUpTo years year && Prim.isUpTo months month
    | _, _ => true
  | _, _ => true

theorem isInRange_eq {args : List (Value M)} (hk : Known F args) : isInRange (args.map F.val) = isInRange args := by
  unfold isInRange
  rcases args with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩ <;> cases M.dayLimits <;> first
    | rfl
    | simp only [List.map_cons, List.map_nil, number?_eq hk.head, number?_eq hk.tail.head]

/-- The time of the first day of a month. -/
def monthStartOf (inRange : Bool) (ym mn : M.Number) (σ : M.Store) : Res M (Value M) :=
  match Prim.integral? ym, Prim.integral? mn with
  | some y, some (.ofNat m) => match inRange with
    | false => Prim.pure Prim.empty σ
    | true => match Prim.integral? (M := M) (M.numOf (.int (Calendar.monthStart y m * Calendar.msPerDay))) with
      | some n => match decide (n = Calendar.monthStart y m * Calendar.msPerDay) with
        | true => Prim.pure (.num (M.numOf (.int (Calendar.monthStart y m * Calendar.msPerDay)))) σ
        | false => Prim.pure Prim.empty σ
      | none => Prim.pure Prim.empty σ
  | _, _ => Prim.badArgs σ

theorem monthStart_is (E : Env M) (ym mn : M.Number) (args : List (Value M)) (σ : M.Store) :
    Prim.monthStart E (.num ym :: .num mn :: args) σ = monthStartOf (isInRange args) ym mn σ := by
  have : isInRange args = match M.dayLimits, args with
      | some (years, months), [.num year, .num month, _] => Prim.isUpTo years year && Prim.isUpTo months month
      | _, _ => true := by
    unfold isInRange
    cases M.dayLimits with
    | none => rfl
    | some p => rcases args with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩ <;> first
      | rfl
      | (cases v <;> first
          | rfl
          | (cases w <;> rfl))
  rw [this]; rfl

theorem monthStartOf_alike (hR : R σ τ) (inRange : Bool) (ym mn : M.Number) :
    Alike F R F.val (monthStartOf inRange ym mn σ : Res M (Value M)) (monthStartOf inRange ym mn τ) := by
  unfold monthStartOf
  split
  · split
    · exact .ok hR
    · split
      · split <;> exact .ok hR
      · exact .ok hR
  · exact .fail

namespace Prims

theorem mul : Follows (M := M) Prim.mul := by
  intro F R h E σ τ hR args hk
  have ha := realArith_alike (F := F) hR RealTerm.mul hk
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals (try simp only [List.map_cons, List.map_nil, Filling.val, hk] at ha ⊢)
  all_goals first
    | exact ha
    | arith_case hR hk
    | (simp only [Prim.mul]; split <;> first | exact ok_same hR (val_scaledTen ..) | exact .fail)

theorem pow : Follows (M := M) Prim.pow := by
  intro F R h E σ τ hR args hk
  unfold Prim.pow
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact withRoom_alike hR _ _ _ _ (bigPow_alike hR _ _)
    · exact .fail
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact ok_same hR (val_scaledTen ..)
    · split
      · exact defined_alike hR _
      · exact largePower_alike hR _ _
  · exact .fail

theorem modulo : Follows (M := M) Prim.modulo := by
  intro F R h E σ τ hR args hk
  unfold Prim.modulo
  split
  · exact defined_alike hR _
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact .ok hR
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem floor : Follows (M := M) Prim.floor := by
  intro F R h E σ τ hR args hk
  unfold Prim.floor
  split
  · exact defined_alike hR _
  · exact .ok hR
  · exact .fail

theorem shiftLeft32 : Follows (M := M) Prim.shiftLeft32 := fun _ _ _ _ hR args _ => shift_alike hR _ args
theorem shiftRightSigned32 : Follows (M := M) Prim.shiftRightSigned32 := fun _ _ _ _ hR args _ => shift_alike hR _ args
theorem shiftRightZero32 : Follows (M := M) Prim.shiftRightZero32 := fun _ _ _ _ hR args _ => shift_alike hR _ args

theorem shiftLeftBigInt : Follows (M := M) Prim.shiftLeftBigInt := by
  intro F R h E σ τ hR args hk
  unfold Prim.shiftLeftBigInt
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact bigOf_alike hR _
    · split
      · exact bigOf_alike hR _
      · exact .fail
    · exact .fail
  · exact .fail

theorem shortestDecimal : Follows (M := M) Prim.shortestDecimal := by
  intro F R h E σ τ hR args hk
  unfold Prim.shortestDecimal
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact newList_alike' h hR rfl
    · exact .fail
  · exact .fail

theorem closestInteger : Follows (M := M) Prim.closestInteger := by
  intro F R h E σ τ hR args hk
  unfold Prim.closestInteger
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · split
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

theorem leadingZeros : Follows (M := M) Prim.leadingZeros := by
  intro F R h E σ τ hR args hk
  unfold Prim.leadingZeros
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact .ok hR
    · split
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

theorem sumOfSquares : Follows (M := M) Prim.sumOfSquares := by
  intro F R h E σ τ hR args hk
  unfold Prim.sumOfSquares
  split
  · simp only [List.map_cons, List.map_nil, Filling.val, h.elems _ hR]
    split
    · next qs hq =>
      obtain ⟨xs, hx, _⟩ := Option.bind_eq_some_iff.1 hq
      rw [numbersOf_sound hx, hq]
      exact .ok hR
    · exact .fail
  · exact .fail

/-- spec 025 FR2: a Number near a real number, when the implementation computes with no unknown. -/
theorem approximate : CarriesIf (M := M) hasClearLists Prim.approximate := by
  intro F K R h hF E σ τ hR args hc hs
  have hk := hF.of_clears hc
  unfold Prim.approximate
  split
  · next x f given =>
    have hg := givenNumbers_eq h hF hR (K.clears_cons (K.clears_cons hc).2).2 fun r hr => List.all_eq_true.1 hs (.list r) (.tail _ (.tail _ hr))
    simp only [List.map_cons, show F.val (.enum f : Value M) = .enum f from rfl, real?_eq hk.head, hg]
    split
    · split
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

theorem implementationChoice : Follows (M := M) Prim.implementationChoice := by
  intro F R h E σ τ hR args hk
  unfold Prim.implementationChoice
  split
  · simp only [List.map_cons, List.map_nil, finite?_eq hk.head, finite?_eq hk.tail.tail.head]
    split
    · split
      · exact .ok hR
      · exact .ok hR
    · exact .fail
  · exact .fail

theorem monthStart : Follows (M := M) Prim.monthStart := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, _ | ⟨w, args⟩⟩
  · exact .fail
  · cases v <;> exact .fail
  · cases v with
    | num ym => cases w with
      | num mn =>
        simp only [List.map_cons, Filling.val, monthStart_is, isInRange_eq hk.tail.tail]
        exact monthStartOf_alike hR ..
      | _ => exact .fail
    | _ => exact .fail

end Prims

end Facts
