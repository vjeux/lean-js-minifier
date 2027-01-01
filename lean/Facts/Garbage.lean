import Facts.Lists

/-!
# The search for garbage, with unknowns

Garbage is what nothing refers to that a run still uses (§9.9). Which values these are doesn't depend on where they are: the search follows the same references in the same
order. An unknown that it comes to stops it, since what that stands for may refer to something else (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What a value refers to -/

/-- Whether none of some addresses is that of an unknown. -/
def Knowledge.clearRefs {S : Sorts} (K : Knowledge S) (rs : List Ref) : Bool := rs.all fun r => (K.shape r).isNone

theorem Knowledge.clearRefs_iff {rs : List Ref} : K.clearRefs rs = true ↔ ∀ r ∈ rs, K.shape r = none := by
  simp only [Knowledge.clearRefs, List.all_eq_true, Option.isNone_iff_eq_none]

mutual
theorem addRefs_map (hF : F.Knows K) : ∀ (v : Value M) (acc : List Ref), (∀ r ∈ v.refs, K.shape r = none) → (F.val v).addRefs (acc.map F.addr) = (v.addRefs acc).map F.addr
  | .sym r, _, hv => by rw [hF.sym (hv r (.head _))]; rfl
  | .completion _ v w, acc, hv => by
    have hv₁ : ∀ r ∈ v.refs, K.shape r = none := fun r hr => hv r (show r ∈ v.addRefs w.refs from Val.mem_addRefs.2 (.inl hr))
    have hv₂ : ∀ r ∈ w.refs, K.shape r = none := fun r hr => hv r (show r ∈ v.addRefs w.refs from Val.mem_addRefs.2 (.inr hr))
    simp only [Filling.val, Val.addRefs, addRefs_map hF w acc hv₂, addRefs_map hF v _ hv₁]
  | .closure _ vs, acc, hv | .rest vs, acc, hv => by simp only [Filling.val, Val.addRefs]; exact addRefsOfList_map hF vs acc hv
  | .prop o k, acc, hv => by simp only [Filling.val, Val.addRefs, addRefs_map hF k acc fun r hr => hv r (.tail _ hr), List.map_cons]
  | .undefined, _, _ | .null, _, _ | .bool _, _, _ | .str _, _, _ | .num _, _, _ | .big _, _, _ | .obj _, _, _ | .math _, _, _ | .enum _, _, _ | .list _, _, _
  | .record _, _, _ | .alg _, _, _ | .node _ _, _, _ | .text _, _, _ | .real _, _, _ | .charSet _, _, _ | .interval _ _ _, _, _ | .absent, _, _ => rfl
theorem addRefsOfList_map (hF : F.Knows K) : ∀ (vs : List (Value M)) (acc : List Ref), (∀ r ∈ Val.refsOfList vs, K.shape r = none) →
    Val.addRefsOfList (F.vals vs) (acc.map F.addr) = (Val.addRefsOfList vs acc).map F.addr
  | [], _, _ => rfl
  | v :: vs, acc, hv => by
    simp only [Filling.vals, Val.addRefsOfList, addRefs_map hF v acc fun r hr => hv r (Val.mem_refsOfList.2 ⟨v, .head _, hr⟩)]
    exact addRefsOfList_map hF vs _ fun r hr => let ⟨w, hw, hr⟩ := Val.mem_refsOfList.1 hr; hv r (Val.mem_refsOfList.2 ⟨w, .tail _ hw, hr⟩)
end

theorem refs_map (hF : F.Knows K) {v : Value M} (hv : ∀ r ∈ v.refs, K.shape r = none) : (F.val v).refs = v.refs.map F.addr := addRefs_map hF v [] hv

theorem refsOfList_map (hF : F.Knows K) {vs : List (Value M)} (hv : ∀ r ∈ Val.refsOfList vs, K.shape r = none) :
    Val.refsOfList (vs.map F.val) = (Val.refsOfList vs).map F.addr := by
  rw [← F.vals_eq]; exact addRefsOfList_map hF vs [] hv

/-! ## What a cell keeps -/

theorem addFields_map (hF : F.Knows K) : ∀ (fs : List (Name × Value M)) (acc : List Ref), (∀ f v, (f, v) ∈ fs → Garbage.isWeak f = false → ∀ r ∈ v.refs, K.shape r = none) →
    Garbage.addFields (F.fields fs) (acc.map F.addr) = (Garbage.addFields fs acc).map F.addr
  | [], _, _ => rfl
  | (f, v) :: fs, acc, hv => by
    have ih (acc : List Ref) := addFields_map hF fs acc fun g w hw => hv g w (.tail _ hw)
    show Garbage.addFields (F.fields fs) (match Garbage.isWeak f with | true => acc.map F.addr | false => (F.val v).addRefs (acc.map F.addr)) =
      (Garbage.addFields fs (match Garbage.isWeak f with | true => acc | false => v.addRefs acc)).map F.addr
    cases hf : Garbage.isWeak f with
    | true => exact ih acc
    | false => simp only [addRefs_map hF v acc (hv f v (.head _) hf)]; exact ih _

theorem addElems_map (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : ∀ (n : Nat) (acc : List Ref),
    (∀ i v, M.elem σ r i = some v → ∀ s ∈ v.refs, K.shape s = none) → Garbage.addElems τ (F.addr r) n (acc.map F.addr) = (Garbage.addElems σ r n acc).map F.addr
  | 0, _, _ => rfl
  | n + 1, acc, hv => by
    have ih (acc : List Ref) := addElems_map h hF hR r n acc hv
    simp only [Garbage.addElems, h.elem r n hR]
    cases he : M.elem σ r n with
    | none => exact ih acc
    | some v => simp only [Option.map_some, addRefs_map hF v acc (hv n v he)]; exact ih _

theorem addProps_map (hF : F.Knows K) : ∀ (ps : List (Key M.toSorts × Property M.toSorts)) (acc : List Ref), (∀ k p, (k, p) ∈ ps → ∀ r ∈ p.refs, K.shape r = none) →
    Garbage.addProps (ps.map fun p => (F.key p.1, F.property p.2)) (acc.map F.addr) = (Garbage.addProps ps acc).map F.addr
  | [], _, _ => rfl
  | (k, p) :: ps, acc, hv => by
    have ih (acc : List Ref) := addProps_map hF ps acc fun j q hq => hv j q (.tail _ hq)
    have hk (acc : List Ref) : (F.key k).val.addRefs (acc.map F.addr) = (k.val.addRefs acc).map F.addr := by cases k <;> rfl
    have hp : (F.property p).addRefs (acc.map F.addr) = (p.addRefs acc).map F.addr := by
      have hv := hv k p (.head _)
      cases p with
      | data v w e c => exact addRefs_map hF v.val acc hv
      | accessor g s e c =>
        simp only [Filling.property, Property.addRefs, Filling.lang]
        rw [addRefs_map hF s.val acc fun r hr => hv r (List.mem_append.2 (.inr hr)), addRefs_map hF g.val _ fun r hr => hv r (List.mem_append.2 (.inl hr))]
    simp only [List.map_cons, Garbage.addProps, hp, hk, ih]

theorem addBindings_map (hF : F.Knows K) : ∀ (bs : List (M.Str × Binding M.toSorts)) (acc : List Ref), (∀ n b, (n, b) ∈ bs → ∀ r ∈ b.refs, K.shape r = none) →
    Garbage.addBindings (bs.map fun p => (p.1, F.binding p.2)) (acc.map F.addr) = (Garbage.addBindings bs acc).map F.addr
  | [], _, _ => rfl
  | (n, b) :: bs, acc, hv => by
    have ih (acc : List Ref) := addBindings_map hF bs acc fun m c hc => hv m c (.tail _ hc)
    have hb : (F.binding b).refs = b.refs.map F.addr := by
      have hv := hv n b (.head _)
      cases b with
      | direct v m s d => exact refs_map hF hv
      | uninitialized m s d => rfl
      | indirect m n => exact refs_map hF hv
    simp only [List.map_cons, Garbage.addBindings, hb, ← List.map_append, ih]

theorem addFrames_map (hF : F.Knows K) : ∀ (fs : List (Frame M.toSorts)) (acc : List Ref), (∀ f ∈ fs, ∀ r ∈ f.refs, K.shape r = none) →
    Garbage.addFrames (fs.map F.frame) (acc.map F.addr) = (Garbage.addFrames fs acc).map F.addr
  | [], _, _ => rfl
  | f :: fs, acc, hv => by
    have ih (acc : List Ref) := addFrames_map hF fs acc fun g hg => hv g (.tail _ hg)
    have hf : (F.frame f).refs = f.refs.map F.addr := by
      have hv := hv f (.head _)
      cases f with
      | alg id pc L d => exact refsOfList_map hF hv
      | resumed c d => rfl
    simp only [List.map_cons, Garbage.addFrames, hf, ← List.map_append, ih]

theorem isForeign_eq (h : Fills M F R) (hR : R σ τ) (home : Name) (r : Ref) : Garbage.isForeign home τ (F.addr r) = Garbage.isForeign home σ r := by
  unfold Garbage.isForeign
  rw [h.field r _ hR]
  generalize M.field σ r n%"AgentSignifier" = v
  by_kind v

/-- When nothing is an unknown that a cell keeps, it keeps the same with the cells elsewhere. -/
theorem kept_map (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (r : Ref) (acc : List Ref) (hv : ∀ s ∈ Garbage.kept home σ r [], K.shape s = none) :
    Garbage.kept home τ (F.addr r) (acc.map F.addr) = (Garbage.kept home σ r acc).map F.addr := by
  unfold Garbage.kept
  rw [isForeign_eq h hR]
  cases hh : Garbage.isForeign home σ r with
  | true => rfl
  | false =>
    have of {s : Ref} (hs : Garbage.Refers σ r s) : K.shape s = none := hv s (Garbage.mem_kept.2 (.inl ⟨hh, hs⟩))
    simp only [h.suspended r hR, h.bindings r hR, h.props r hR, h.length r hR, h.fields r hR]
    rw [addFrames_map hF _ _ fun f hf s hs => of (.frame hf hs), addBindings_map hF _ _ fun n b hb s hs => of (.binding hb hs),
      addProps_map hF _ _ fun k p hp s hs => of (.prop hp (.inr hs)),
      addElems_map h hF hR r _ _ fun i v hi s hs => of (.elem (List.mem_of_getElem? ((M.laws.elem_eq σ r i).symm.trans hi)) hs),
      addFields_map hF _ _ fun f v hf hw s hs => of (.field hf hw hs)]

/-! ## Marks -/

/-- Two sets of addresses that are the same with the cells elsewhere, and in which the same values wait. -/
structure MarksFilled (F : Filling M.toSorts) (m m' : Garbage.Marks M) : Prop where
  ok : m.Ok
  ok' : m'.Ok
  has : ∀ r, m'.has (F.addr r) = m.has r
  waiting : ∀ r, m'.waiting (F.addr r) = (m.waiting r).map F.val

namespace MarksFilled
variable {m m' : Garbage.Marks M}

theorem new (σ τ : M.Store) : MarksFilled F (Garbage.Marks.new σ) (Garbage.Marks.new τ) := by
  obtain ⟨ok, hs⟩ := Garbage.Marks.new_spec σ
  obtain ⟨ok', ht⟩ := Garbage.Marks.new_spec τ
  refine ⟨ok, ok', fun r => ?_, fun r => ?_⟩
  · unfold Garbage.Marks.has; rw [hs, ht]
  · unfold Garbage.Marks.waiting; rw [hs, ht]; rfl

theorem add (hm : MarksFilled F m m') (r : Ref) : MarksFilled F (m.add r) (m'.add (F.addr r)) := by
  obtain ⟨ok, hh, hw⟩ := Garbage.Marks.add_spec hm.ok r
  obtain ⟨ok', hh', hw'⟩ := Garbage.Marks.add_spec hm.ok' (F.addr r)
  refine ⟨ok, ok', fun s => ?_, fun s => ?_⟩
  · rw [Bool.eq_iff_iff, hh', hh, hm.has]
    exact or_congr_left ⟨F.addr_inj, congrArg _⟩
  · rw [hw', hw]
    by_cases hs : s = r
    · rw [ite_eq_left hs, ite_eq_left (congrArg _ hs)]; rfl
    · rw [ite_eq_right hs, ite_eq_right fun e => hs (F.addr_inj e), hm.waiting]

theorem wait (hm : MarksFilled F m m') {r : Ref} (hr : m.has r = false) (v : Value M) : MarksFilled F (m.wait r v) (m'.wait (F.addr r) (F.val v)) := by
  obtain ⟨ok, hh, hw⟩ := Garbage.Marks.wait_spec hm.ok hr v
  obtain ⟨ok', hh', hw'⟩ := Garbage.Marks.wait_spec hm.ok' ((hm.has r).trans hr) (F.val v)
  refine ⟨ok, ok', fun s => by rw [hh', hh, hm.has], fun s => ?_⟩
  rw [hw', hw]
  by_cases hs : s = r
  · rw [ite_eq_left hs, ite_eq_left (congrArg _ hs), hm.waiting]; rfl
  · rw [ite_eq_right hs, ite_eq_right fun e => hs (F.addr_inj e), hm.waiting]

theorem addAll : ∀ (rs : List Ref) {m m' : Garbage.Marks M}, MarksFilled F m m' → MarksFilled F (Garbage.Marks.addAll rs m) (Garbage.Marks.addAll (rs.map F.addr) m')
  | [], _, _, hm => hm
  | r :: rs, _, _, hm => addAll rs (hm.add r)

end MarksFilled

/-! ## What is held weakly -/

/-- An address and a value, with the unknowns filled in. -/
def Filling.pair (F : Filling M.toSorts) (p : Ref × Value M) : Ref × Value M := (F.addr p.1, F.val p.2)

theorem addPairs_map (hF : F.Knows K) : ∀ (ps : List (Ref × Value M)) {m m' : Garbage.Marks M} (todo : List Ref), MarksFilled F m m' →
    (∀ p ∈ ps, ∀ r ∈ p.2.refs, K.shape r = none) →
    MarksFilled F (Garbage.addPairs ps m todo).1 (Garbage.addPairs (ps.map F.pair) m' (todo.map F.addr)).1 ∧
      (Garbage.addPairs (ps.map F.pair) m' (todo.map F.addr)).2 = (Garbage.addPairs ps m todo).2.map F.addr
  | [], _, _, _, hm, _ => ⟨hm, rfl⟩
  | (k, v) :: ps, m, m', todo, hm, hv => by
    simp only [List.map_cons, Filling.pair, Garbage.addPairs, hm.has]
    cases hk : m.has k with
    | true =>
      simp only [addRefs_map hF v todo (hv _ (.head _))]
      exact addPairs_map hF ps _ hm fun p hp => hv p (.tail _ hp)
    | false => exact addPairs_map hF ps todo (hm.wait hk v) fun p hp => hv p (.tail _ hp)

theorem entriesOf_map (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hv : ∀ s ∈ Garbage.entriesOf σ r, K.shape s = none) :
    Garbage.entriesOf τ (F.addr r) = (Garbage.entriesOf σ r).map F.addr := by
  unfold Garbage.entriesOf at hv ⊢
  rw [h.field r _ hR]
  revert hv
  generalize M.field σ r n%"WeakMapData" = v
  intro hv
  cases v with
  | list es => simp only [Filling.val, h.elems es hR]; exact refsOfList_map hF hv
  | sym r => by_unknown
  | _ => rfl

theorem elemsOf_map (h : Fills M F R) (hR : R σ τ) (v : Value M) : Garbage.elemsOf τ (F.val v) = (Garbage.elemsOf σ v).map F.val := by
  cases v with
  | list r => exact h.elems r hR
  | sym r => by_unknown
  | _ => rfl

theorem isHolder_eq (h : Fills M F R) (hR : R σ τ) (r : Ref) : Garbage.isHolder τ (F.addr r) = Garbage.isHolder σ r := by
  unfold Garbage.isHolder
  rw [h.fields r hR]
  exact List.any_map

/-- The values that something may hold weakly: the target of a WeakRef or of a cell, the members of a WeakSet, and the keys of a WeakMap. -/
def candidates (σ : M.Store) (r : Ref) : List (Value M) :=
  M.field σ r n%"WeakRefTarget" :: Garbage.elemsOf σ (M.field σ r n%"WeakSetData") ++ (Garbage.entriesOf σ r).map fun p => M.field σ p n%"Key"

/-- Whether no unknown is among them, and none in the values of a WeakMap. -/
def Knowledge.holdsClear (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Bool :=
  K.clearRefs (Garbage.entriesOf σ r) && K.clearRefs (Val.refsOfList (candidates σ r)) &&
    K.clearRefs (Val.refsOfList ((Garbage.entriesOf σ r).map fun p => M.field σ p n%"Value"))

/-- `Knowledge.holdsClear`, address by address. -/
structure HoldsClear (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Prop where
  entries : ∀ p ∈ Garbage.entriesOf σ r, K.shape p = none
  held : ∀ v ∈ candidates σ r, ∀ s ∈ v.refs, K.shape s = none
  values : ∀ p ∈ Garbage.entriesOf σ r, ∀ s ∈ (M.field σ p n%"Value").refs, K.shape s = none

theorem Knowledge.holdsClear_iff {r : Ref} (hc : K.holdsClear σ r = true) : HoldsClear K σ r := by
  simp only [Knowledge.holdsClear, Bool.and_eq_true, Knowledge.clearRefs_iff] at hc
  exact ⟨hc.1.1, fun v hv s hs => hc.1.2 s (Val.mem_refsOfList.2 ⟨v, hv, hs⟩), fun p hp s hs => hc.2 s (Val.mem_refsOfList.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, hs⟩)⟩

theorem HoldsClear.keys {r : Ref} (hc : HoldsClear K σ r) : ∀ p ∈ Garbage.entriesOf σ r, ∀ s ∈ (M.field σ p n%"Key").refs, K.shape s = none :=
  fun p hp => hc.held _ (List.mem_append.2 (.inr (List.mem_map.2 ⟨p, hp, rfl⟩)))

theorem pairsOf_map (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hc : HoldsClear K σ r) : Garbage.pairsOf τ (F.addr r) = (Garbage.pairsOf σ r).map F.pair := by
  have each : ∀ ps : List Ref, (∀ p ∈ ps, ∀ s ∈ (M.field σ p n%"Key").refs, K.shape s = none) →
      ((ps.map F.addr).flatMap fun p => (M.field τ p n%"Key").refs.map fun k => (k, M.field τ p n%"Value")) =
        (ps.flatMap fun p => (M.field σ p n%"Key").refs.map fun k => (k, M.field σ p n%"Value")).map F.pair := by
    intro ps hv
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ih fun q hq => hv q (.tail _ hq), h.field p _ hR, refs_map hF (hv p (.head _)), List.map_map]
      rfl
  unfold Garbage.pairsOf
  rw [entriesOf_map h hF hR hc.entries]
  exact each _ hc.keys

theorem held_map (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hc : HoldsClear K σ r) : Garbage.held τ (F.addr r) = (Garbage.held σ r).map F.val := by
  have hm : candidates τ (F.addr r) = (candidates σ r).map F.val := by
    simp only [candidates, h.field r _ hR, elemsOf_map h hR, entriesOf_map h hF hR hc.entries, List.map_cons, List.map_append, List.map_map, List.cons_append]
    refine congrArg (F.val _ :: _ ++ ·) (List.map_congr_left fun p _ => ?_)
    exact h.field p _ hR
  show (candidates τ (F.addr r)).filter Garbage.isTarget = ((candidates σ r).filter Garbage.isTarget).map F.val
  rw [hm, List.filter_map]
  refine congrArg (List.map F.val) (List.filter_congr fun v hv => ?_)
  have hv := hc.held v hv
  cases v with
  | sym s => show Garbage.isTarget (F.val (.sym s)) = _; rw [hF.sym (hv s (.head _))]; rfl
  | _ => rfl

theorem others_map (hF : F.Knows K) : ∀ (vs : List (Value M)) {m m' : Garbage.Marks M}, MarksFilled F m m' → (∀ v ∈ vs, ∀ r ∈ v.refs, K.shape r = none) →
    Garbage.others (vs.map F.val) m' = (Garbage.others vs m).map F.val
  | [], _, _, _, _ => rfl
  | v :: vs, m, m', hm, hv => by
    have hr := refs_map hF (hv v (.head _))
    have ha : m'.hasAny (F.val v) = m.hasAny v := by
      unfold Garbage.Marks.hasAny
      rw [hr, List.any_map]
      exact congrArg _ (funext hm.has)
    have rest {m m' : Garbage.Marks M} (hm : MarksFilled F m m') := others_map hF vs hm fun w hw => hv w (.tail _ hw)
    simp only [List.map_cons, Garbage.others, ha]
    cases m.hasAny v with
    | true => exact rest hm
    | false => simp only [List.map_cons, hr, rest (hm.addAll v.refs)]

/-! ## The search -/

/-- Whether `Garbage.search` comes to no unknown. It goes the same way. -/
def Knowledge.searchesClear (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) : (fuel : Nat) → (todo : List Ref) → Garbage.Found M → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => true
  | n + 1, r :: todo, { marks, holders } => match marks.has r with
    | true => K.searchesClear home σ n todo { marks, holders }
    | false => match K.clearRefs (Garbage.kept home σ r []) && K.clearRefs (Val.refsOfList (marks.waiting r)) with
      | false => false
      | true =>
        let todo := Garbage.kept home σ r (Val.addRefsOfList (marks.waiting r) todo)
        let marks := marks.add r
        match Garbage.isHolder σ r with
        | true => match K.holdsClear σ r with
          | false => false
          | true => match Garbage.addPairs (Garbage.pairsOf σ r) marks todo with
            | (marks, todo) => K.searchesClear home σ n todo { marks, holders := r :: holders }
        | false => K.searchesClear home σ n todo { marks, holders }

/-- What a search finds, with the cells elsewhere. -/
structure FoundFilled (K : Knowledge M.toSorts) (F : Filling M.toSorts) (σ : M.Store) (G G' : Garbage.Found M) : Prop where
  marks : MarksFilled F G.marks G'.marks
  holders : G'.holders = G.holders.map F.addr
  clear : ∀ r ∈ G.holders, HoldsClear K σ r

theorem search_map (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) : ∀ (n : Nat) (todo : List Ref) {G G' F₁ : Garbage.Found M}, FoundFilled K F σ G G' →
    K.searchesClear home σ n todo G = true → Garbage.search home σ n todo G = some F₁ →
    ∃ F₂, Garbage.search home τ n (todo.map F.addr) G' = some F₂ ∧ FoundFilled K F σ F₁ F₂
  | n, [], G, G', F₁, hG, _, hs => by
    obtain rfl : G = F₁ := by cases n <;> simpa [Garbage.search] using hs
    exact ⟨G', by cases n <;> rfl, hG⟩
  | 0, _ :: _, _, _, _, _, _, hs => by simp [Garbage.search] at hs
  | n + 1, r :: todo, ⟨m, hs⟩, ⟨m', hs'⟩, F₁, hG, hc, hf => by
    have hh : m'.has (F.addr r) = m.has r := hG.marks.has r
    simp only [Knowledge.searchesClear] at hc
    simp only [Garbage.search] at hf
    simp only [List.map_cons, Garbage.search, hh]
    cases hr : m.has r with
    | true =>
      rw [hr] at hc hf
      exact search_map h hF hR home n todo ⟨hG.marks, hG.holders, hG.clear⟩ hc hf
    | false =>
      rw [hr] at hc hf
      simp only at hc hf ⊢
      split at hc
      · cases hc
      · next hk =>
        rw [Bool.and_eq_true, Knowledge.clearRefs_iff, Knowledge.clearRefs_iff] at hk
        have ht : Garbage.kept home τ (F.addr r) (Val.addRefsOfList (m'.waiting (F.addr r)) (todo.map F.addr)) =
            (Garbage.kept home σ r (Val.addRefsOfList (m.waiting r) todo)).map F.addr := by
          rw [show m'.waiting (F.addr r) = _ from hG.marks.waiting r, ← F.vals_eq, addRefsOfList_map hF _ _ hk.2, kept_map h hF hR home r _ hk.1]
        rw [ht, isHolder_eq h hR]
        generalize Garbage.kept home σ r (Val.addRefsOfList (m.waiting r) todo) = todo at hc hf ⊢
        cases hi : Garbage.isHolder σ r with
        | false =>
          rw [hi] at hc hf
          exact search_map h hF hR home n todo (G := ⟨m.add r, hs⟩) (G' := ⟨m'.add (F.addr r), hs'⟩) ⟨hG.marks.add r, hG.holders, hG.clear⟩ hc hf
        | true =>
          rw [hi] at hc hf
          simp only at hc hf ⊢
          split at hc
          · cases hc
          · next hy =>
            have hy := Knowledge.holdsClear_iff hy
            have hp := addPairs_map hF (Garbage.pairsOf σ r) todo (hG.marks.add r) fun p hp s hs => by
              obtain ⟨e, he, _, hv⟩ := Garbage.mem_pairsOf.1 (show (p.1, p.2) ∈ _ from hp)
              rw [hv] at hs
              exact hy.values e he s hs
            rw [pairsOf_map h hF hR hy]
            have hn := search_map h hF hR home n (Garbage.addPairs (Garbage.pairsOf σ r) (m.add r) todo).2
              (G := ⟨(Garbage.addPairs (Garbage.pairsOf σ r) (m.add r) todo).1, r :: hs⟩)
              (G' := ⟨(Garbage.addPairs ((Garbage.pairsOf σ r).map F.pair) (m'.add (F.addr r)) (todo.map F.addr)).1, F.addr r :: hs'⟩)
              ⟨hp.1, congrArg (F.addr r :: ·) hG.holders, fun s hs => by
                rcases List.mem_cons.1 hs with rfl | hs
                · exact hy
                · exact hG.clear s hs⟩ hc hf
            rw [← hp.2] at hn
            exact hn

/-- spec 020 FR8: what is garbage doesn't depend on where the cells are, when the search for it comes to no unknown. -/
theorem garbage_map (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (roots : List Ref) {vs : List (Value M)}
    (hc : K.searchesClear home σ 1000000000000 roots { marks := .new σ } = true) (hv : Garbage.garbage home σ roots = some vs) :
    Garbage.garbage home τ (roots.map F.addr) = some (vs.map F.val) := by
  obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨G', hG', hf⟩ := search_map h hF hR home _ roots (G' := { marks := .new τ }) ⟨.new σ τ, rfl, fun _ h => by cases h⟩ hc hG
  refine Option.map_eq_some_iff.2 ⟨G', hG', ?_⟩
  have held : ∀ rs : List Ref, (∀ r ∈ rs, HoldsClear K σ r) → (rs.map F.addr).flatMap (Garbage.held τ) = (rs.flatMap (Garbage.held σ)).map F.val := by
    intro rs hr
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, held_map h hF hR (hr r (.head _)), ih fun s hs => hr s (.tail _ hs)]
  have hs : ∀ r ∈ G.holders.reverse, HoldsClear K σ r := fun r hr => hf.clear r (List.mem_reverse.1 hr)
  rw [hf.holders, ← List.map_reverse, held _ hs]
  refine others_map hF _ hf.marks fun v hv => ?_
  obtain ⟨r, hr, hv⟩ := List.mem_flatMap.1 hv
  exact (hs r hr).held v (List.mem_filter.1 hv).1

theorem roots_map (hF : F.Knows K) {callers : List (Frame M.toSorts)} {context : List Ref} {agent : Ref} (hc : ∀ r ∈ Garbage.roots callers context agent, K.shape r = none) :
    Garbage.roots (callers.map F.frame) (context.map F.addr) (F.addr agent) = (Garbage.roots callers context agent).map F.addr := by
  unfold Garbage.roots at hc ⊢
  rw [List.map_append, List.map_cons]
  refine congrArg (F.addr agent :: context.map F.addr ++ ·) (addFrames_map hF callers [] fun f hf r hr => hc r ?_)
  exact List.mem_append.2 (.inr (Garbage.mem_addFrames.2 (.inl ⟨f, hf, hr⟩)))

/-- Whether neither what a run still uses nor what can be reached from there has an unknown in it. -/
def reachesClear : Check M := fun K E args σ => match args with
  | [.list held] => match M.field σ E.agent n%"Signifier" with
    | .enum home =>
      let roots := Garbage.roots E.callers E.context E.agent ++ Val.refsOfList (M.elems σ held)
      K.clearRefs roots && K.searchesClear home σ 1000000000000 roots { marks := .new σ }
    | _ => true
  | _ => true

theorem Prims.garbage : CarriesIf (M := M) reachesClear Prim.garbage := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.garbage
  split
  · next held =>
    simp only [reachesClear] at hs
    simp only [List.map_cons, List.map_nil, Filling.val, Filling.env, h.field E.agent _ hR, h.elems held hR]
    revert hs
    generalize M.field σ E.agent n%"Signifier" = v
    intro hs
    cases v with
    | enum home =>
      simp only [Bool.and_eq_true, Knowledge.clearRefs_iff] at hs
      simp only [Filling.val]
      rw [roots_map hF fun r hr => hs.1 r (List.mem_append.2 (.inl hr)), refsOfList_map hF fun r hr => hs.1 r (List.mem_append.2 (.inr hr)), ← List.map_append]
      cases hg : Garbage.garbage home σ (Garbage.roots E.callers E.context E.agent ++ Val.refsOfList (M.elems σ held)) with
      | none => exact .fail
      | some vs => rw [garbage_map h hF hR home _ hs.2 hg]; exact newList_alike h hR vs
    | _ => exact .fail
  · exact .fail

end Facts
