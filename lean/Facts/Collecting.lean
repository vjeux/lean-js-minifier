import Facts.Evaluate

/-!
# Collecting garbage

An engine can take what nothing in use refers to out of the places that hold it weakly (§9.9, `Ecma.Machine.Garbage`). With unknowns it takes what the search of `Facts.Garbage`
finds: what the machine takes with any values in their place, each thing where it is there (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-! ## Taking it -/

/-- Takes what is taken out of the places that hold it weakly, at each of some addresses (`Garbage.take`). -/
def Knowledge.take (K : Knowledge M.toSorts) (isTaken : Value M → Bool) : List Ref → M.Store → M.Store
  | [], σ => σ
  | r :: rs, σ => K.take isTaken rs <| Garbage.emptyEntries isTaken (K.entriesOf σ r) <| Garbage.emptySet isTaken r <| Garbage.emptyTarget isTaken r σ

/-- Whether something is a FinalizationRegistry with a cell about something that is taken (`Garbage.hasTaken`). -/
def Knowledge.hasTaken (K : Knowledge M.toSorts) (σ : M.Store) (isTaken : Value M → Bool) (r : Ref) : Bool :=
  (K.refsOfList (Garbage.elemsOf σ (M.field σ r n%"Cells"))).any fun c => isTaken (M.field σ c n%"WeakRefTarget")

/-- Which of `chosen` can be taken together (`Garbage.together`). -/
def Knowledge.together (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (Garbage.Taking M) :=
  match K.garbage home σ roots with
  | none => none
  | some vs =>
    let asked := Garbage.Marks.addAll (K.refsOfList chosen) (.new σ)
    match K.reached home σ (K.addRefsOfList (vs.filter fun v => !K.hasAny asked v) roots) with
    | none => none
    | some f => some { holders := f.holders.reverse, isTaken := fun v => K.hasAny asked v && !K.hasAny f.marks v }

/-- Takes what can be taken of `chosen` (`Garbage.collect`). -/
def Knowledge.collect (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (List Ref × M.Store) :=
  (K.together home σ roots chosen).map fun t => (t.holders.filter (K.hasTaken σ t.isTaken), K.take t.isTaken t.holders σ)

theorem emptyField_keeps (h : Fills M F R) (hR : R σ τ) (r : Ref) (f : Name) : R (Garbage.emptyField r f σ) (Garbage.emptyField (F.addr r) f τ) := by
  unfold Garbage.emptyField
  rw [h.kind r hR]
  cases M.kind σ r with
  | none => exact hR
  | some _ => exact h.setField r f Garbage.empty hR

section
variable {isTaken isTaken' : Value M → Bool} (ht : ∀ v, isTaken' (F.val v) = isTaken v)
include ht

theorem emptyTarget_keeps (h : Fills M F R) (hR : R σ τ) (r : Ref) : R (Garbage.emptyTarget isTaken r σ) (Garbage.emptyTarget isTaken' (F.addr r) τ) := by
  unfold Garbage.emptyTarget
  rw [h.field r _ hR, ht]
  cases isTaken (M.field σ r n%"WeakRefTarget") with
  | true => exact emptyField_keeps h hR r _
  | false => exact hR

theorem emptyMembers_map : ∀ vs : List (Value M), Garbage.emptyMembers isTaken' (vs.map F.val) = (Garbage.emptyMembers isTaken vs).map F.val
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, Garbage.emptyMembers, ht, emptyMembers_map vs]
    cases isTaken v <;> rfl

theorem emptySet_keeps (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : R (Garbage.emptySet isTaken r σ) (Garbage.emptySet isTaken' (F.addr r) τ) := by
  unfold Garbage.emptySet
  rw [h.field r _ hR]
  cases M.field σ r n%"WeakSetData" with
  | list l =>
    simp only [Filling.val, h.elems l hR, h.kind l hR, List.any_map, emptyMembers_map ht]
    rw [show isTaken' ∘ F.val = isTaken from funext ht]
    cases (M.elems σ l).any isTaken with
    | false => exact hR
    | true => cases M.kind σ l with
      | none => exact hR
      | some _ => exact h.setElems l _ hR
  | sym s => rcases hF.cases s with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact hR
  | _ => exact hR

theorem emptyEntries_keeps (h : Fills M F R) : ∀ (ps : List Ref) {σ τ : M.Store}, R σ τ → R (Garbage.emptyEntries isTaken ps σ) (Garbage.emptyEntries isTaken' (ps.map F.addr) τ)
  | [], _, _, hR => hR
  | p :: ps, σ, τ, hR => by
    simp only [List.map_cons, Garbage.emptyEntries]
    refine emptyEntries_keeps h ps ?_
    rw [h.field p _ hR, ht]
    cases isTaken (M.field σ p n%"Key") with
    | true => exact emptyField_keeps h (emptyField_keeps h hR p _) p _
    | false => exact hR

theorem take_keeps (h : Fills M F R) (hF : F.Knows K) : ∀ (rs : List Ref) {σ τ : M.Store}, R σ τ → R (K.take isTaken rs σ) (Garbage.take isTaken' (rs.map F.addr) τ)
  | [], _, _, hR => hR
  | r :: rs, σ, τ, hR => by
    simp only [List.map_cons, Garbage.take, Knowledge.take, entriesOf_val h hF hR]
    exact take_keeps h hF rs (emptyEntries_keeps ht h _ (emptySet_keeps ht h hF (emptyTarget_keeps ht h hR r) r))

theorem hasTaken_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : Garbage.hasTaken τ isTaken' (F.addr r) = K.hasTaken σ isTaken r := by
  unfold Garbage.hasTaken Knowledge.hasTaken
  rw [h.field r _ hR, elemsOf_val h hF hR, refsOfList_val hF, List.any_map]
  refine congrArg (List.any _) (funext fun c => ?_)
  show isTaken' (M.field τ (F.addr c) n%"WeakRefTarget") = _
  rw [h.field c _ hR, ht]

end

/-- What is taken is the same, each thing where it is. -/
structure TakingFilled (F : Filling M.toSorts) (t t' : Garbage.Taking M) : Prop where
  holders : t'.holders = t.holders.map F.addr
  isTaken : ∀ v, t'.isTaken (F.val v) = t.isTaken v

theorem together_filled (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {t : Garbage.Taking M}
    (hs : K.together home σ roots chosen = some t) : ∃ t', Garbage.together home τ (roots.map F.addr) (chosen.map F.val) = some t' ∧ TakingFilled F t t' := by
  unfold Knowledge.together at hs
  unfold Garbage.together
  cases hg : K.garbage home σ roots with
  | none => rw [hg] at hs; cases hs
  | some vs =>
    rw [hg] at hs
    rw [garbage_filled h hF hR home roots hg]
    have ha : MarksFilled F (Garbage.Marks.addAll (K.refsOfList chosen) (.new σ)) (Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ)) := by
      rw [refsOfList_val hF]
      exact (MarksFilled.new σ τ).addAll _
    simp only at hs ⊢
    revert ha
    generalize Garbage.Marks.addAll (K.refsOfList chosen) (.new σ) = asked at hs
    generalize Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ) = asked'
    intro ha
    have hv : (vs.map F.val).filter (fun v => !asked'.hasAny v) = (vs.filter fun v => !K.hasAny asked v).map F.val := by
      rw [List.filter_map]
      exact congrArg (fun p => (vs.filter p).map F.val) (funext fun v => congrArg not (ha.hasAny hF v))
    rw [hv, addRefsOfList_val hF]
    cases hr : K.reached home σ (K.addRefsOfList (vs.filter fun v => !K.hasAny asked v) roots) with
    | none => rw [hr] at hs; cases hs
    | some f =>
      rw [hr] at hs
      cases hs
      obtain ⟨f', hf', hm, hh⟩ := reached_filled h hF hR home _ hr
      rw [hf']
      refine ⟨_, rfl, ?_, fun v => ?_⟩
      · show f'.holders.reverse = _
        rw [hh, List.map_reverse]
      · show (asked'.hasAny (F.val v) && !f'.marks.hasAny (F.val v)) = (K.hasAny asked v && !K.hasAny f.marks v)
        rw [ha.hasAny hF, hm.hasAny hF]

theorem collect_filled (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {registries : List Ref} {σ' : M.Store}
    (hs : K.collect home σ roots chosen = some (registries, σ')) :
    ∃ τ', Garbage.collect home τ (roots.map F.addr) (chosen.map F.val) = some (registries.map F.addr, τ') ∧ R σ' τ' := by
  unfold Knowledge.collect at hs
  unfold Garbage.collect
  cases hg : K.together home σ roots chosen with
  | none => rw [hg] at hs; cases hs
  | some t =>
    rw [hg] at hs
    cases hs
    obtain ⟨t', ht', hh, hi⟩ := together_filled h hF hR home roots chosen hg
    rw [ht', Option.map_some, hh]
    refine ⟨_, congrArg (fun l => some (l, _)) ?_, take_keeps hi h hF t.holders hR⟩
    rw [List.filter_map]
    exact congrArg (fun p => (t.holders.filter p).map F.addr) (funext fun r => hasTaken_eq hi h hF hR r)

/-- Takes what was chosen of the garbage, where some values are not known (`Act.takeGarbage`). -/
def Knowledge.takeGarbage (K : Knowledge M.toSorts) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match vs, M.field σ E.agent n%"Signifier" with
  | [.list chosen, .list held, .list registries], .enum home =>
    match K.collect home σ (K.roots E.callers cx E.agent ++ K.refsOfList (M.elems σ held)) (M.elems σ chosen) with
    | some (fgs, σ) => .ok (M.setElems σ registries (M.elems σ registries ++ fgs.map .obj)) cx
    | none => .fail unknownFault σ
  | _, _ => .fail unknownFault σ

/-- spec 020 FR8: garbage is taken with unknowns as it is with any values in their place. -/
theorem takeGarbage_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.takeGarbage E vs σ cx) (Act.takeGarbage (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  unfold Knowledge.takeGarbage
  split
  · next chosen held registries home hs =>
    split
    · next fgs σ' hg =>
      obtain ⟨τ', hg', hR'⟩ := collect_filled h hF hR home _ _ hg
      rw [List.map_append, ← refsOfList_val hF, ← roots_val hF, ← h.elems held hR, ← h.elems chosen hR] at hg'
      have hs' : M.field τ (F.env E).agent n%"Signifier" = .enum home := (h.field _ _ hR).trans (by rw [hs]; rfl)
      simp only [List.map_cons, List.map_nil, Filling.val, Act.takeGarbage, hs']
      rw [show Garbage.collect home τ (Garbage.roots (F.env E).callers (cx.map F.addr) (F.env E).agent ++ Val.refsOfList (M.elems τ (F.addr held))) (M.elems τ (F.addr chosen)) = _ from hg']
      have := h.setElems registries (M.elems σ' registries ++ fgs.map .obj) hR'
      rw [List.map_append, ← h.elems registries hR', List.map_map] at this
      simp only [List.map_map]
      exact .ok this
    · exact .fail
  · exact .fail

end Facts
