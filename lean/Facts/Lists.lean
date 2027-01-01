import Facts.Conditions

/-!
# More primitives on Lists, with unknowns

A search in a List compares its elements with a value, and an element can be an unknown even when that value is none. So a search has a condition: it has to be
known of the elements whether they are the same (spec 020 FR8, spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## Searches -/

/-- Whether it is known of each element of a List if it is the one that is looked for, up to that one. -/
def tellsFirst : Check M := fun K _ args σ => match args with
  | .list r :: v :: more => (K.amongIn (!more.isEmpty) v (M.elems σ r)).isSome
  | _ => true

/-- The same of all elements. -/
def tellsElements : Check M := fun K _ args σ => match args with
  | .list r :: v :: more => (M.elems σ r).all fun w => (K.sameIn (!more.isEmpty) v w).isSome
  | _ => true

theorem position_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)} (i : Nat), (K.amongIn byValue v ws).isSome = true →
    Prim.position (sameIn byValue (F.val v)) i (ws.map F.val) = Prim.position (sameIn byValue v) i ws
  | [], _, _ => rfl
  | w :: ws, i, hk => by
    unfold Knowledge.amongIn at hk
    cases hs : K.sameIn byValue v w with
    | none => simp only [hs] at hk; cases hk
    | some b =>
      simp only [List.map_cons, Prim.position, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
      cases b with
      | true => rfl
      | false => simp only [hs] at hk; exact position_eq hF (i + 1) hk

theorem count_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)}, (∀ w ∈ ws, (K.sameIn byValue v w).isSome = true) →
    Prim.count (sameIn byValue (F.val v)) (ws.map F.val) = Prim.count (sameIn byValue v) ws
  | [], _ => rfl
  | w :: ws, hk => by
    obtain ⟨b, hs⟩ := Option.isSome_iff_exists.1 (hk w (.head _))
    simp only [List.map_cons, Prim.count, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs, count_eq hF fun w hw => hk w (.tail _ hw)]

/-! ## New Lists, and Lists of numbers -/

/-- A new List of natural numbers. -/
theorem newNats_alike (h : Fills M F R) (hR : R σ τ) (ns : List Nat) : Alike F R F.val (Prim.newList (ns.map Prim.nat) σ) (Prim.newList (ns.map Prim.nat) τ) :=
  newList_alike' h hR (by rw [List.map_map]; rfl)

/-- The natural numbers that a List holds: an unknown is none. -/
theorem natsOf_eq : ∀ vs : List (Value M), natsOf (vs.map F.val) = natsOf vs
  | [] => rfl
  | v :: vs => by
    cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n => simp only [List.map_cons, Filling.val, natsOf, natsOf_eq vs]
        | negSucc n => rfl
      | _ => rfl
    | sym r => rw [List.map_cons]; by_unknown
    | _ => rfl

/-! ## Sorting -/

theorem insertBy_eq (h : Fills M F R) (hR : R σ τ) (f : Name) (k : Int) (v : Value M) : ∀ vs : List (Value M),
    Prim.insertBy τ f k (F.val v) (vs.map F.val) = (Prim.insertBy σ f k v vs).map (List.map F.val)
  | [] => rfl
  | w :: vs => by
    cases w with
    | record s =>
      simp only [List.map_cons, Filling.val, Prim.insertBy, h.field s f hR, insertBy_eq h hR f k v vs]
      generalize M.field σ s f = u
      cases u with
      | math a => cases a with
        | int m =>
          simp only [Filling.val]
          cases decide (k < m) with
          | true => rfl
          | false => cases Prim.insertBy σ f k v vs <;> rfl
        | _ => rfl
      | sym r => by_unknown
      | _ => rfl
    | sym r => rw [List.map_cons]; by_unknown
    | _ => rfl

theorem sortRecords_eq (h : Fills M F R) (hR : R σ τ) (f : Name) : ∀ vs sorted : List (Value M),
    Prim.sortRecords τ f (vs.map F.val) (sorted.map F.val) = (Prim.sortRecords σ f vs sorted).map (List.map F.val)
  | [], _ => rfl
  | w :: vs, sorted => by
    cases w with
    | record s =>
      have hi (k : Int) := insertBy_eq h hR f k (.record s) sorted
      simp only [Filling.val] at hi
      simp only [List.map_cons, Filling.val, Prim.sortRecords, h.field s f hR, hi]
      generalize M.field σ s f = u
      cases u with
      | math a => cases a with
        | int k =>
          simp only [Filling.val]
          cases Prim.insertBy σ f k (.record s) sorted with
          | none => rfl
          | some sorted => exact sortRecords_eq h hR f vs sorted
        | _ => rfl
      | sym r => by_unknown
      | _ => rfl
    | sym r => rw [List.map_cons]; by_unknown
    | _ => rfl

/-! ## Entries -/

theorem pairs_alike (h : Fills M F R) : ∀ (fs : List (Name × Value M)) {σ τ : M.Store}, R σ τ →
    (Prim.pairs (F.fields fs) τ).1 = (Prim.pairs fs σ).1.map F.val ∧ R (Prim.pairs fs σ).2 (Prim.pairs (F.fields fs) τ).2
  | [], _, _, hR => ⟨rfl, hR⟩
  | (f, v) :: fs, σ, τ, hR => by
    have hr := h.alloc_ref n%"List" [] hR
    have hs := h.setElems (M.alloc σ n%"List" []).1 [.enum f, v] (h.alloc n%"List" [] hR)
    rw [← hr] at hs
    have ih := pairs_alike h fs hs
    refine ⟨?_, ih.2⟩
    show Val.list (M.alloc τ n%"List" []).1 :: (Prim.pairs (F.fields fs) _).1 = _ :: _
    exact congr (congrArg _ (congrArg Val.list hr)) ih.1

namespace Prims

/-- spec 025 FR2: "the index of" a value, when it is known of each element up to that one whether it is it. -/
theorem indexOf : CarriesIf (M := M) tellsFirst Prim.indexOf := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.indexOf
  split
  · next r v more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, h.elems r hR, position_eq hF 0 hs]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem occurrences : CarriesIf (M := M) tellsElements Prim.occurrences := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.occurrences
  split
  · next r v more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, h.elems r hR, count_eq hF (List.all_eq_true.1 hs)]
    exact .ok hR
  · exact .fail

theorem allButLast : Follows (M := M) Prim.allButLast := by
  intro F R h E σ τ hR args hk
  unfold Prim.allButLast
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    cases M.elems σ r with
    | nil => exact .fail
    | cons v vs =>
      show Alike F R F.val (Prim.newList (v :: vs).dropLast σ) (Prim.newList ((v :: vs).map F.val).dropLast τ)
      rw [← List.map_dropLast]
      exact newList_alike h hR _
  · exact .fail

theorem sortedBy : Follows (M := M) Prim.sortedBy := by
  intro F R h E σ τ hR args hk
  unfold Prim.sortedBy
  split
  · next r f =>
    have hs := sortRecords_eq h hR f (M.elems σ r) []
    rw [List.map_nil] at hs
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, hs]
    cases Prim.sortRecords σ f (M.elems σ r) [] with
    | none => exact .fail
    | some vs => exact newList_alike h hR vs
  · exact .fail

theorem entries : Carries (M := M) Prim.entries := by
  intro F K R h hF E σ τ hR args hc
  unfold Prim.entries
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, allFieldsOf_eq h hF hR]
    cases Prim.allFieldsOf σ r with
    | error why => exact .fail
    | ok fs =>
      have hp := pairs_alike h fs hR
      show Alike F R F.val (Prim.newList (Prim.pairs fs σ).1 (Prim.pairs fs σ).2) (Prim.newList (Prim.pairs (F.fields fs) τ).1 (Prim.pairs (F.fields fs) τ).2)
      rw [hp.1]
      exact newList_alike h hp.2 _
  · exact .fail

end Prims

end Facts
