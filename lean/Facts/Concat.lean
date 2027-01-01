import EcmaEngine.StringCorrect
import Facts.Knows

/-!
# One form for each concatenation

`"Clicked " + n + " times"` puts three Strings together in two steps, and a template literal does it in one. Both give the same String, so both have to be the same term. Therefore a
concatenation is looked up in a normal form: with the parts of each part that is a concatenation itself, known Strings that are side by side as one, and no empty String. Any two
ways to put the same parts together have the same normal form (spec 025 FR4).
-/

namespace Facts

open Ecma Ecma.Machine
open EcmaEngine.StringCorrect (unitsOfAll concatAll_units strUnits_empty)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## The normal form -/

/-- Whether a value is a String, known or not. -/
def Knowledge.isText (K : Knowledge M.toSorts) : Value M → Bool
  | .str _ => true
  | .sym r => match K.shape r with
    | some (.string _) => true
    | _ => false
  | _ => false

/-- The parts that a value has in a concatenation: those of an unknown that is one itself, and otherwise the value alone. -/
def Knowledge.partsOf (K : Knowledge M.toSorts) (v : Value M) : List (Value M) :=
  match v with
  | .sym r => match K.pieces r with
    | some vs => match K.make .concat vs, vs.all K.isText with
      | some (.sym r'), true => match Nat.beq r r' with
        | true => vs
        | false => [v]
      | _, _ => [v]
    | none => [v]
  | _ => [v]

/-- Some parts, where known Strings that are side by side are one, and none is empty. -/
def gathered : List (Value M) → List (Value M)
  | [] => []
  | .str s :: vs => match gathered vs with
    | .str t :: ws => .str (M.strConcat s t) :: ws
    | ws => match M.strUnits s with
      | [] => ws
      | _ => .str s :: ws
  | v :: vs => v :: gathered vs

/-- The concatenation of some parts, each a String, when its value is known. -/
def Knowledge.join (K : Knowledge M.toSorts) (vs : List (Value M)) : Told M.toSorts (Value M) :=
  match gathered (vs.flatMap K.partsOf) with
  | [] => .ok (.str (M.strOfUnits []))
  | [v] => .ok v
  | vs => K.valueOf .concat vs

/-! ## It is the same String -/

/-- All of some values are Strings, and these are their code units, one after the other. -/
inductive Spells : List (Value M) → List Nat → Prop where
  | nil : Spells [] []
  | cons (s : M.Str) {vs : List (Value M)} {us : List Nat} (h : Spells vs us) : Spells (.str s :: vs) (M.strUnits s ++ us)

theorem Spells.append {vs ws : List (Value M)} {us us' : List Nat} (h : Spells vs us) (h' : Spells ws us') : Spells (vs ++ ws) (us ++ us') := by
  induction h with
  | nil => exact h'
  | cons s _ ih => rw [List.append_assoc]; exact .cons s ih

theorem spells_of_strings : ∀ {vs : List (Value M)} {ss : List M.Str}, strings vs = some ss → Spells vs (unitsOfAll ss)
  | [], _, h => by cases h; exact .nil
  | v :: vs, ss, h => by
    cases v with
    | str s =>
      simp only [strings, Option.map_eq_some_iff] at h
      obtain ⟨ts, hts, rfl⟩ := h
      exact .cons s (spells_of_strings hts)
    | _ => cases h

theorem Spells.strings {vs : List (Value M)} {us : List Nat} (h : Spells vs us) : ∃ ss, Facts.strings vs = some ss ∧ unitsOfAll ss = us := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons s _ ih =>
    obtain ⟨ss, hs, rfl⟩ := ih
    exact ⟨s :: ss, by simp only [Facts.strings, hs, Option.map_some], rfl⟩

/-- Their concatenation is the String with these code units. -/
theorem Spells.value {vs : List (Value M)} {us : List Nat} (h : Spells vs us) : ∃ s, Op.concat.value vs = some (.str s) ∧ M.strUnits s = us := by
  obtain ⟨ss, hs, rfl⟩ := h.strings
  exact ⟨Prim.concatAll 64 ss, by simp only [Op.value, hs, Option.map_some], concatAll_units 64 ss⟩

theorem spells_one {v : Value M} {us : List Nat} (h : Spells [v] us) : ∃ s, v = .str s ∧ M.strUnits s = us := by
  cases h with
  | cons s h => cases h; exact ⟨s, rfl, (List.append_nil _).symm⟩

theorem isText_sound (hF : F.Knows K) {v : Value M} (h : K.isText v = true) : ∃ s, F.val v = .str s := by
  cases v with
  | str s => exact ⟨s, rfl⟩
  | sym r =>
    simp only [Knowledge.isText] at h
    split at h
    · next n hr =>
      have := hF.val_has (v := .sym r) hr
      revert this
      generalize F.val (.sym r) = v
      intro hv
      cases hv with
      | string s _ => exact ⟨s, rfl⟩
    · cases h
  | _ => cases h

theorem spells_of_texts (hF : F.Knows K) : ∀ {vs : List (Value M)}, vs.all K.isText = true → ∃ us, Spells (vs.map F.val) us
  | [], _ => ⟨[], .nil⟩
  | v :: vs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨us, hs⟩ := spells_of_texts hF h.2
    obtain ⟨s, hv⟩ := isText_sound hF h.1
    exact ⟨_, by rw [List.map_cons, hv]; exact .cons s hs⟩

theorem partsOf_spells (hF : F.Knows K) {v : Value M} {us : List Nat} (h : Spells [F.val v] us) : Spells ((K.partsOf v).map F.val) us := by
  unfold Knowledge.partsOf
  split
  case h_2 => exact h
  next r =>
  split
  case h_2 => exact h
  next vs _ =>
  split
  case h_2 => exact h
  next r' hm ht =>
  split
  case h_2 => exact h
  next hr =>
  obtain rfl := Nat.eq_of_beq_eq_true hr
  obtain ⟨us', hs⟩ := spells_of_texts hF ht
  obtain ⟨s, hv, hu⟩ := hs.value
  obtain ⟨t, ht, rfl⟩ := spells_one h
  have := hF.made _ _ _ _ hm hv
  cases this.symm.trans ht
  rw [hu]; exact hs

theorem flat_spells (hF : F.Knows K) : ∀ {vs : List (Value M)} {us : List Nat}, Spells (vs.map F.val) us → Spells ((vs.flatMap K.partsOf).map F.val) us
  | [], _, h => h
  | v :: vs, us, h => by
    rw [List.map_cons] at h
    generalize hv : F.val v = w at h
    cases h with
    | cons s h =>
      rw [List.flatMap_cons, List.map_append]
      refine (partsOf_spells hF ?_).append (flat_spells hF h)
      rw [hv, ← List.append_nil (M.strUnits s)]
      exact .cons s .nil

theorem gathered_spells : ∀ {vs : List (Value M)} {us : List Nat}, Spells (vs.map F.val) us → Spells ((gathered vs).map F.val) us
  | [], _, h => h
  | v :: vs, us, h => by
    rw [List.map_cons] at h
    generalize hv : F.val v = w at h
    cases h with
    | cons s h =>
      have ih := gathered_spells h
      unfold gathered
      split
      · next hn => cases hn
      · next s' vs' e =>
        cases e
        cases hv
        split
        · next t ws e =>
          rw [e, List.map_cons] at ih
          cases ih with
          | cons _ ih =>
            have := Spells.cons (M.strConcat s t) ih
            rw [M.laws.strUnits_concat, List.append_assoc] at this
            exact this
        · split
          · next e => rw [e]; exact ih
          · exact .cons s ih
      · next v' vs' _ e =>
        cases e
        rw [List.map_cons, hv]
        exact .cons s ih

/-- spec 025 FR4: a concatenation in its normal form is the same String. -/
theorem join_sound (hF : F.Knows K) {vs : List (Value M)} {v : Value M} {ss : List M.Str} (h : K.join vs = .ok v) (hs : strings (vs.map F.val) = some ss) :
    F.val v = .str (Prim.concatAll 64 ss) := by
  have is {s : M.Str} (hu : M.strUnits s = unitsOfAll ss) : (.str s : Value M) = .str (Prim.concatAll 64 ss) :=
    congrArg Val.str (M.laws.strUnits_inj _ _ (hu.trans (concatAll_units 64 ss).symm))
  have spelled := gathered_spells (flat_spells hF (spells_of_strings hs))
  unfold Knowledge.join at h
  split at h
  · next e =>
    rw [e] at spelled
    cases h
    generalize unitsOfAll ss = us at spelled is
    cases spelled
    exact is strUnits_empty
  · next w e =>
    rw [e] at spelled
    cases h
    obtain ⟨s, hv, hu⟩ := spells_one spelled
    exact hv.trans (is hu)
  · obtain ⟨s, hv, hu⟩ := spelled.value
    exact (hF.valueOf h hv).trans (is hu)

end Facts
