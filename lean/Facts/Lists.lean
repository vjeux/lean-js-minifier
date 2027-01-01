import Facts.Conditions

/-!
# More primitives on Lists, with unknowns

A search in a List compares its elements with a value, and an element can be an unknown even when that value is none. So a search has a condition: it has to be
known of each element whether it is the same (spec 020 FR8, spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## Searches -/

/-- The Symbol of an unknown is no value that has no unknown in it. -/
theorem Knowledge.is_not_clear {r : Ref} {s : Shape} {w : Value M} (hr : K.shape r = some s) (hw : K.clear w = true) :
    isSame (.sym r) w = false ∧ isSame w (.sym r) = false := by
  cases w with
  | sym r' =>
    have ne : r ≠ r' := fun e => by rw [e, show K.shape r' = none from Option.isNone_iff_eq_none.1 hw] at hr; cases hr
    exact ⟨Bool.eq_false_iff.2 fun e => ne (Nat.eq_of_beq_eq_true e), Bool.eq_false_iff.2 fun e => ne (Nat.eq_of_beq_eq_true e).symm⟩
  | prop o k => exact ⟨rfl, isSameFlat_other _ _ _ fun _ _ h => by cases h⟩
  | _ => exact ⟨rfl, rfl⟩

theorem Knowledge.of_some {v : Value M} {s : Shape} (h : K.of v = some s) : ∃ r, v = .sym r ∧ K.shape r = some s := by
  cases v <;> first
    | (cases h; done)
    | exact ⟨_, rfl, h⟩

/-- What is known of two values is what the machine says of them, with the unknowns as they are. -/
theorem Knowledge.same_is {v w : Value M} {b : Bool} (h : K.same v w = some b) : isSame v w = b := by
  unfold Knowledge.same at h
  split at h
  · cases h; rfl
  · split at h
    · next s hs _ =>
      split at h
      · next hd =>
        cases h
        obtain ⟨r, rfl, hr⟩ := Knowledge.of_some hs
        exact (Knowledge.is_not_clear hr (Bool.and_eq_true_iff.1 hd).1).1
      · cases h
    · next s _ hs =>
      split at h
      · next hd =>
        cases h
        obtain ⟨r, rfl, hr⟩ := Knowledge.of_some hs
        exact (Knowledge.is_not_clear hr (Bool.and_eq_true_iff.1 hd).1).2
      · cases h
    · cases h

/-- Whether it is known if two values are the same, whatever the unknowns are. -/
def Knowledge.tells (K : Knowledge M.toSorts) (byValue : Bool) (v w : Value M) : Bool :=
  match byValue with
  | true => K.clear v && K.clear w
  | false => (K.same v w).isSome

theorem Knowledge.tells_sound (hF : F.Knows K) {byValue : Bool} {v w : Value M} (h : K.tells byValue v w = true) :
    sameIn byValue (F.val v) (F.val w) = sameIn byValue v w := by
  cases byValue with
  | true =>
    simp only [Knowledge.tells, Bool.and_eq_true] at h
    exact isSameByValue_eq hF v w h.1 h.2
  | false =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
    exact (Knowledge.same_sound hF hb).trans (Knowledge.same_is hb).symm

/-- Whether it is known of each element of a List if it is the value that a primitive looks for. -/
def tellsElements : Check M := fun K _ args σ => match args with
  | .list r :: v :: more => (M.elems σ r).all (K.tells (!more.isEmpty) v)
  | _ => true

theorem position_eq {f g : Value M → Bool} : ∀ (i : Nat) {vs : List (Value M)}, (∀ v ∈ vs, g (F.val v) = f v) → Prim.position g i (vs.map F.val) = Prim.position f i vs
  | _, [], _ => rfl
  | i, v :: vs, h => by simp only [List.map_cons, Prim.position, h v (.head _), position_eq (i + 1) fun w hw => h w (.tail _ hw)]

theorem count_eq {f g : Value M → Bool} : ∀ {vs : List (Value M)}, (∀ v ∈ vs, g (F.val v) = f v) → Prim.count g (vs.map F.val) = Prim.count f vs
  | [], _ => rfl
  | v :: vs, h => by simp only [List.map_cons, Prim.count, h v (.head _), count_eq fun w hw => h w (.tail _ hw)]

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

/-- spec 025 FR2: "the index of" a value, when it is known of each element whether it is that one. -/
theorem indexOf : CarriesIf (M := M) tellsElements Prim.indexOf := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.indexOf
  split
  · next r v more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, h.elems r hR]
    rw [position_eq (f := sameIn (!more.isEmpty) v) 0 fun w hw => Knowledge.tells_sound hF (List.all_eq_true.1 hs w hw)]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem occurrences : CarriesIf (M := M) tellsElements Prim.occurrences := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.occurrences
  split
  · next r v more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, h.elems r hR]
    rw [count_eq (f := sameIn (!more.isEmpty) v) fun w hw => Knowledge.tells_sound hF (List.all_eq_true.1 hs w hw)]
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
