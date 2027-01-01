import Facts.Evaluate

/-!
# Collecting garbage

What is still in use is found by following the addresses in values (§9.9, `Ecma.Machine.Garbage`). An unknown is a Number or a String, so there is no address in it. The Symbol that stands for
it has one, and here the same search leaves it out. So it finds what the machine finds with any values in the place of the unknowns: the same things in the same order, each where it is
there (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-! ## The addresses in values -/

mutual
/-- The addresses in a value, but those of unknowns, in front of `acc` (`Val.addRefs`). -/
def Knowledge.addRefs (K : Knowledge M.toSorts) : Value M → (acc : List Ref) → List Ref
  | .sym r, acc => match K.shape r with
    | none => r :: acc
    | some _ => acc
  | .obj r, acc | .list r, acc | .record r, acc | .node r _, acc => r :: acc
  | .completion _ v w, acc => K.addRefs v (K.addRefs w acc)
  | .closure _ vs, acc | .rest vs, acc => K.addRefsOfList vs acc
  | .prop o k, acc => o :: K.addRefs k acc
  | _, acc => acc
/-- The same of some values. -/
def Knowledge.addRefsOfList (K : Knowledge M.toSorts) : List (Value M) → (acc : List Ref) → List Ref
  | [], acc => acc
  | v :: vs, acc => K.addRefsOfList vs (K.addRefs v acc)
end

/-- The addresses in a value, but those of unknowns (`Val.refs`). -/
def Knowledge.refs (K : Knowledge M.toSorts) (v : Value M) : List Ref := K.addRefs v []
/-- The same of some values (`Val.refsOfList`). -/
def Knowledge.refsOfList (K : Knowledge M.toSorts) (vs : List (Value M)) : List Ref := K.addRefsOfList vs []

mutual
theorem addRefs_val (hF : F.Knows K) : ∀ (v : Value M) (acc : List Ref), (F.val v).addRefs (acc.map F.addr) = (K.addRefs v acc).map F.addr
  | .sym r, acc => by
    rw [Knowledge.addRefs]
    split
    · next h => rw [hF.sym h]; rfl
    · next s h =>
      have hv := hF.val_has (v := .sym r) h
      revert hv
      generalize F.val (.sym r) = v
      intro hv
      cases hv <;> rfl
  | .completion t v w, acc => by rw [Filling.val, Val.addRefs, addRefs_val hF w acc, addRefs_val hF v, Knowledge.addRefs]
  | .closure a vs, acc => by rw [Filling.val, Val.addRefs, F.vals_eq, addRefsOfList_val hF vs acc, Knowledge.addRefs]
  | .rest vs, acc => by rw [Filling.val, Val.addRefs, F.vals_eq, addRefsOfList_val hF vs acc, Knowledge.addRefs]
  | .prop o k, acc => by rw [Filling.val, Val.addRefs, addRefs_val hF k acc, Knowledge.addRefs]; rfl
  | .obj _, _ | .list _, _ | .record _, _ | .node _ _, _ | .undefined, _ | .null, _ | .bool _, _ | .str _, _ | .num _, _ | .big _, _ | .math _, _ | .enum _, _ | .alg _, _
  | .text _, _ | .real _, _ | .charSet _, _ | .interval _ _ _, _ | .absent, _ => by simp only [Filling.val, Val.addRefs, Knowledge.addRefs, List.map_cons]
theorem addRefsOfList_val (hF : F.Knows K) : ∀ (vs : List (Value M)) (acc : List Ref), Val.addRefsOfList (vs.map F.val) (acc.map F.addr) = (K.addRefsOfList vs acc).map F.addr
  | [], _ => rfl
  | v :: vs, acc => by rw [List.map_cons, Val.addRefsOfList, addRefs_val hF v acc, addRefsOfList_val hF vs, Knowledge.addRefsOfList]
end

theorem refs_val (hF : F.Knows K) (v : Value M) : (F.val v).refs = (K.refs v).map F.addr := addRefs_val hF v []
theorem refsOfList_val (hF : F.Knows K) (vs : List (Value M)) : Val.refsOfList (vs.map F.val) = (K.refsOfList vs).map F.addr := addRefsOfList_val hF vs []

/-- Addresses that are found go in front. -/
theorem append_val (hF : F.Knows K) (v : Value M) (acc : List Ref) : (F.val v).refs ++ acc.map F.addr = (K.addRefs v acc).map F.addr :=
  (Val.addRefs_eq _ _).symm.trans (addRefs_val hF v acc)

/-! ## What is kept -/

/-- The addresses in some fields that keep their values (`Garbage.addFields`). -/
def Knowledge.addFields (K : Knowledge M.toSorts) : List (Name × Value M) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (f, v) :: fs, acc => K.addFields fs (match Garbage.isWeak f with | true => acc | false => K.addRefs v acc)

/-- The addresses in the first `n` elements at an address (`Garbage.addElems`). -/
def Knowledge.addElems (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : (n : Nat) → (acc : List Ref) → List Ref
  | 0, acc => acc
  | n + 1, acc => K.addElems σ r n (match M.elem σ r n with | some v => K.addRefs v acc | none => acc)

/-- The addresses in some properties (`Garbage.addProps`). No key is an unknown. -/
def Knowledge.addProps (K : Knowledge M.toSorts) : List (Key M.toSorts × Property M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (k, p) :: ps, acc => K.addProps ps (k.val.addRefs (match p with | .data v .. => K.addRefs v.val acc | .accessor g s .. => K.addRefs g.val (K.addRefs s.val acc)))

/-- The addresses in some bindings (`Garbage.addBindings`). -/
def Knowledge.addBindings (K : Knowledge M.toSorts) : List (M.Str × Binding M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (_, b) :: bs, acc => K.addBindings bs (match b with | .direct v .. => K.addRefs v.val acc | .uninitialized .. => acc | .indirect m _ => K.addRefs m acc)

/-- The addresses in some activations (`Garbage.addFrames`). -/
def Knowledge.addFrames (K : Knowledge M.toSorts) : List (Frame M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | f :: fs, acc => K.addFrames fs (match f with | .alg _ _ L _ => K.addRefsOfList L.toList acc | .resumed c _ => c :: acc)

/-- What is kept alive by what is at an address (`Garbage.kept`). -/
def Knowledge.kept (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (r : Ref) (acc : List Ref) : List Ref :=
  match Garbage.isForeign home σ r with
  | true => acc
  | false => K.addFields (M.fields σ r) <| K.addElems σ r (M.length σ r) <| K.addProps (M.props σ r) <| K.addBindings (M.bindings σ r) <| K.addFrames (M.suspended σ r) acc

theorem addFields_val (hF : F.Knows K) : ∀ (fs : List (Name × Value M)) (acc : List Ref), Garbage.addFields (F.fields fs) (acc.map F.addr) = (K.addFields fs acc).map F.addr
  | [], _ => rfl
  | (f, v) :: fs, acc => by
    show Garbage.addFields (F.fields fs) (match Garbage.isWeak f with | true => acc.map F.addr | false => (F.val v).addRefs (acc.map F.addr)) = _
    unfold Knowledge.addFields
    cases Garbage.isWeak f with
    | true => exact addFields_val hF fs acc
    | false => simp only [addRefs_val hF v acc]; exact addFields_val hF fs _

theorem addElems_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : ∀ (n : Nat) (acc : List Ref),
    Garbage.addElems τ (F.addr r) n (acc.map F.addr) = (K.addElems σ r n acc).map F.addr
  | 0, _ => rfl
  | n + 1, acc => by
    unfold Garbage.addElems Knowledge.addElems
    rw [h.elem r n hR]
    cases M.elem σ r n with
    | none => exact addElems_val h hF hR r n acc
    | some v => simp only [Option.map_some, addRefs_val hF v acc]; exact addElems_val h hF hR r n _

theorem keyRefs_val (k : Key M.toSorts) (acc : List Ref) : (F.key k).val.addRefs (acc.map F.addr) = (k.val.addRefs acc).map F.addr := by cases k <;> rfl

theorem addProps_val (hF : F.Knows K) : ∀ (ps : List (Key M.toSorts × Property M.toSorts)) (acc : List Ref),
    Garbage.addProps (ps.map fun p => (F.key p.1, F.property p.2)) (acc.map F.addr) = (K.addProps ps acc).map F.addr
  | [], _ => rfl
  | (k, p) :: ps, acc => by
    have hp : (F.property p).addRefs (acc.map F.addr) =
        (match p with | .data v .. => K.addRefs v.val acc | .accessor g s .. => K.addRefs g.val (K.addRefs s.val acc) : List Ref).map F.addr := by
      cases p with
      | data v w e c => exact addRefs_val hF v.val acc
      | accessor g s e c => simp only [Filling.property, Property.addRefs, Filling.lang, addRefs_val hF]
    simp only [List.map_cons, Garbage.addProps, hp, keyRefs_val, addProps_val hF ps, Knowledge.addProps]

theorem addBindings_val (hF : F.Knows K) : ∀ (bs : List (M.Str × Binding M.toSorts)) (acc : List Ref),
    Garbage.addBindings (bs.map fun p => (p.1, F.binding p.2)) (acc.map F.addr) = (K.addBindings bs acc).map F.addr
  | [], _ => rfl
  | (_, b) :: bs, acc => by
    have hb : (F.binding b).refs ++ acc.map F.addr =
        (match b with | .direct v .. => K.addRefs v.val acc | .uninitialized .. => acc | .indirect m _ => K.addRefs m acc : List Ref).map F.addr := by
      cases b with
      | direct v m s d => exact append_val hF v.val acc
      | uninitialized m s d => rfl
      | indirect m n => exact append_val hF m acc
    simp only [List.map_cons, Garbage.addBindings, hb, addBindings_val hF bs, Knowledge.addBindings]

theorem addFrames_val (hF : F.Knows K) : ∀ (fs : List (Frame M.toSorts)) (acc : List Ref), Garbage.addFrames (fs.map F.frame) (acc.map F.addr) = (K.addFrames fs acc).map F.addr
  | [], _ => rfl
  | f :: fs, acc => by
    have hf : (F.frame f).refs ++ acc.map F.addr = (match f with | .alg _ _ L _ => K.addRefsOfList L.toList acc | .resumed c _ => c :: acc : List Ref).map F.addr := by
      cases f with
      | alg id pc L d => exact (Val.addRefsOfList_eq _ _).symm.trans (addRefsOfList_val hF L.toList acc)
      | resumed c d => rfl
    simp only [List.map_cons, Garbage.addFrames, hf, addFrames_val hF fs, Knowledge.addFrames]

theorem isForeign_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (r : Ref) : Garbage.isForeign home τ (F.addr r) = Garbage.isForeign home σ r := by
  unfold Garbage.isForeign
  rw [h.field r _ hR]
  generalize M.field σ r n%"AgentSignifier" = v
  by_value v hF

theorem kept_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (r : Ref) (acc : List Ref) :
    Garbage.kept home τ (F.addr r) (acc.map F.addr) = (K.kept home σ r acc).map F.addr := by
  unfold Garbage.kept Knowledge.kept
  rw [isForeign_eq h hF hR]
  cases Garbage.isForeign home σ r with
  | true => rfl
  | false =>
    simp only [h.suspended r hR, addFrames_val hF, h.bindings r hR, addBindings_val hF, h.props r hR, addProps_val hF, h.length r hR, addElems_val h hF hR, h.fields r hR,
      addFields_val hF]

/-! ## Sets of addresses -/

/-- The same set of addresses, each where it is with the unknowns filled in, and the same values wait for the others. -/
structure MarksFilled (F : Filling M.toSorts) (m m' : Garbage.Marks M) : Prop where
  ok : m.Ok
  ok' : m'.Ok
  has : ∀ r, m'.has (F.addr r) = m.has r
  waiting : ∀ r, m'.waiting (F.addr r) = (m.waiting r).map F.val

/-- Whether one of the addresses in a value is in the set (`Garbage.Marks.hasAny`). -/
def Knowledge.hasAny (K : Knowledge M.toSorts) (m : Garbage.Marks M) (v : Value M) : Bool := (K.refs v).any m.has

theorem addr_eq_iff (r s : Ref) : F.addr r = F.addr s ↔ r = s := ⟨F.addr_inj, congrArg _⟩

namespace MarksFilled

variable {m m' : Garbage.Marks M}

theorem new (σ τ : M.Store) : MarksFilled F (.new σ) (.new τ) := by
  obtain ⟨hok, hat⟩ := Garbage.Marks.new_spec (M := M) σ
  obtain ⟨hok', hat'⟩ := Garbage.Marks.new_spec (M := M) τ
  refine ⟨hok, hok', fun r => ?_, fun r => ?_⟩
  · unfold Garbage.Marks.has; rw [hat, hat']
  · unfold Garbage.Marks.waiting; rw [hat, hat']; rfl

theorem add (hm : MarksFilled F m m') (r : Ref) : MarksFilled F (m.add r) (m'.add (F.addr r)) := by
  obtain ⟨hok, hh, hw⟩ := Garbage.Marks.add_spec hm.ok r
  obtain ⟨hok', hh', hw'⟩ := Garbage.Marks.add_spec hm.ok' (F.addr r)
  refine ⟨hok, hok', fun s => ?_, fun s => ?_⟩
  · rw [Bool.eq_iff_iff, hh', hh, addr_eq_iff, hm.has]
  · rw [hw', hw]
    by_cases hs : s = r
    · rw [ite_eq_left (congrArg _ hs), ite_eq_left hs]; rfl
    · rw [ite_eq_right (fun e => hs (F.addr_inj e)), ite_eq_right hs]; exact hm.waiting s

theorem wait (hm : MarksFilled F m m') {r : Ref} (hr : m.has r = false) (v : Value M) : MarksFilled F (m.wait r v) (m'.wait (F.addr r) (F.val v)) := by
  obtain ⟨hok, hh, hw⟩ := Garbage.Marks.wait_spec hm.ok hr v
  obtain ⟨hok', hh', hw'⟩ := Garbage.Marks.wait_spec hm.ok' ((hm.has r).trans hr) (F.val v)
  refine ⟨hok, hok', fun s => by rw [hh', hh, hm.has], fun s => ?_⟩
  rw [hw', hw]
  by_cases hs : s = r
  · rw [ite_eq_left (congrArg _ hs), ite_eq_left hs, hm.waiting]; rfl
  · rw [ite_eq_right (fun e => hs (F.addr_inj e)), ite_eq_right hs]; exact hm.waiting s

theorem addAll : ∀ (rs : List Ref) {m m' : Garbage.Marks M}, MarksFilled F m m' → MarksFilled F (m.addAll rs) (m'.addAll (rs.map F.addr))
  | [], _, _, hm => hm
  | r :: rs, _, _, hm => addAll rs (hm.add r)

theorem hasAny (hF : F.Knows K) (hm : MarksFilled F m m') (v : Value M) : m'.hasAny (F.val v) = K.hasAny m v := by
  unfold Garbage.Marks.hasAny Knowledge.hasAny
  rw [refs_val hF, List.any_map]
  exact congrArg (List.any _) (funext hm.has)

end MarksFilled

/-! ## The search -/

/-- The Records that are the entries of a WeakMap (`Garbage.entriesOf`). -/
def Knowledge.entriesOf (K : Knowledge M.toSorts) (σ : M.Store) (map : Ref) : List Ref :=
  match M.field σ map n%"WeakMapData" with
  | .list es => K.refsOfList (M.elems σ es)
  | _ => []

/-- The address of the key and the value of each entry of a WeakMap (`Garbage.pairsOf`). -/
def Knowledge.pairsOf (K : Knowledge M.toSorts) (σ : M.Store) (map : Ref) : List (Ref × Value M) :=
  (K.entriesOf σ map).flatMap fun p => (K.refs (M.field σ p n%"Key")).map fun k => (k, M.field σ p n%"Value")

/-- Follows the value of each entry whose key was found, and lets the others wait (`Garbage.addPairs`). -/
def Knowledge.addPairs (K : Knowledge M.toSorts) : List (Ref × Value M) → Garbage.Marks M → (todo : List Ref) → Garbage.Marks M × List Ref
  | [], m, todo => (m, todo)
  | (k, v) :: ps, m, todo => match m.has k with
    | true => K.addPairs ps m (K.addRefs v todo)
    | false => K.addPairs ps (m.wait k v) todo

/-- Finds everything that can be reached from `todo` (`Garbage.search`). -/
def Knowledge.search (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) : (fuel : Nat) → (todo : List Ref) → Garbage.Found M → Option (Garbage.Found M)
  | _, [], found => some found
  | 0, _ :: _, _ => none
  | n + 1, r :: todo, { marks, holders } => match marks.has r with
    | true => K.search home σ n todo { marks, holders }
    | false =>
      let todo := K.kept home σ r (K.addRefsOfList (marks.waiting r) todo)
      let marks := marks.add r
      match Garbage.isHolder σ r with
      | true => match K.addPairs (K.pairsOf σ r) marks todo with
        | (marks, todo) => K.search home σ n todo { marks, holders := r :: holders }
      | false => K.search home σ n todo { marks, holders }

/-- Finds everything that is alive (`Garbage.reached`). -/
def Knowledge.reached (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) : Option (Garbage.Found M) :=
  K.search home σ 1000000000000 roots { marks := .new σ }

theorem entriesOf_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (map : Ref) : Garbage.entriesOf τ (F.addr map) = (K.entriesOf σ map).map F.addr := by
  unfold Garbage.entriesOf Knowledge.entriesOf
  rw [h.field map _ hR]
  cases M.field σ map n%"WeakMapData" with
  | list es => simp only [Filling.val, h.elems es hR, refsOfList_val hF]
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

/-- The key and the value of an entry, each as it is with the unknowns filled in. -/
def Filling.pair (F : Filling M.toSorts) (p : Ref × Value M) : Ref × Value M := (F.addr p.1, F.val p.2)

theorem pairsOf_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (map : Ref) : Garbage.pairsOf τ (F.addr map) = (K.pairsOf σ map).map F.pair := by
  unfold Garbage.pairsOf Knowledge.pairsOf
  rw [entriesOf_val h hF hR, List.flatMap_map, List.map_flatMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun p => ?_)
  rw [h.field p _ hR, h.field p _ hR, refs_val hF, List.map_map, List.map_map]
  rfl

theorem isHolder_eq (h : Fills M F R) (hR : R σ τ) (r : Ref) : Garbage.isHolder τ (F.addr r) = Garbage.isHolder σ r := by
  unfold Garbage.isHolder
  rw [h.fields r hR, Filling.fields, List.any_map]
  rfl

theorem addPairs_filled (hF : F.Knows K) : ∀ (ps : List (Ref × Value M)) (todo : List Ref) {m m' : Garbage.Marks M}, MarksFilled F m m' →
    MarksFilled F (K.addPairs ps m todo).1 (Garbage.addPairs (ps.map F.pair) m' (todo.map F.addr)).1 ∧
      (Garbage.addPairs (ps.map F.pair) m' (todo.map F.addr)).2 = (K.addPairs ps m todo).2.map F.addr
  | [], _, _, _, hm => ⟨hm, rfl⟩
  | (k, v) :: ps, todo, m, m', hm => by
    simp only [List.map_cons, Filling.pair, Garbage.addPairs, Knowledge.addPairs, hm.has]
    cases hk : m.has k with
    | true => simp only [addRefs_val hF]; exact addPairs_filled hF ps _ hm
    | false => exact addPairs_filled hF ps todo (hm.wait hk v)

/-- Two searches found the same, each thing where it is. -/
structure FoundFilled (F : Filling M.toSorts) (f f' : Garbage.Found M) : Prop where
  marks : MarksFilled F f.marks f'.marks
  holders : f'.holders = f.holders.map F.addr

theorem search_filled (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) : ∀ (n : Nat) (todo : List Ref) {f f' g : Garbage.Found M}, FoundFilled F f f' →
    K.search home σ n todo f = some g → ∃ g', Garbage.search home τ n (todo.map F.addr) f' = some g' ∧ FoundFilled F g g'
  | n, [], f, f', g, hf, hs => by
    obtain rfl : f = g := by cases n <;> simpa [Knowledge.search] using hs
    exact ⟨f', by cases n <;> rfl, hf⟩
  | 0, _ :: _, _, _, _, _, hs => by simp [Knowledge.search] at hs
  | n + 1, r :: todo, ⟨m, hold⟩, ⟨m', hold'⟩, g, hf, hs => by
    have hm : MarksFilled F m m' := hf.marks
    have hh : hold' = hold.map F.addr := hf.holders
    unfold Knowledge.search at hs
    rw [List.map_cons]
    unfold Garbage.search
    rw [hm.has]
    cases hr : m.has r with
    | true =>
      rw [hr] at hs
      exact search_filled h hF hR home n todo hf hs
    | false =>
      rw [hr] at hs
      simp only at hs ⊢
      rw [hm.waiting, addRefsOfList_val hF, kept_val h hF hR, isHolder_eq h hR, pairsOf_val h hF hR]
      generalize K.kept home σ r (K.addRefsOfList (m.waiting r) todo) = next at hs ⊢
      cases hi : Garbage.isHolder σ r with
      | false =>
        rw [hi] at hs
        exact search_filled h hF hR home n next ⟨hm.add r, hh⟩ hs
      | true =>
        rw [hi] at hs
        simp only at hs ⊢
        obtain ⟨hp, ht⟩ := addPairs_filled hF (K.pairsOf σ r) next (hm.add r)
        rw [ht]
        exact search_filled h hF hR home n _ ⟨hp, by rw [hh]; rfl⟩ hs

theorem reached_filled (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (roots : List Ref) {g : Garbage.Found M} (hs : K.reached home σ roots = some g) :
    ∃ g', Garbage.reached home τ (roots.map F.addr) = some g' ∧ FoundFilled F g g' := search_filled h hF hR home _ roots ⟨.new σ τ, rfl⟩ hs

/-! ## What is held weakly -/

/-- Whether a value can be held weakly: an object, or a Symbol that is no unknown. -/
def Knowledge.isTarget (K : Knowledge M.toSorts) : Value M → Bool
  | .obj _ => true
  | .sym r => (K.shape r).isNone
  | _ => false

/-- What an address holds weakly (`Garbage.held`). -/
def Knowledge.held (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : List (Value M) :=
  (M.field σ r n%"WeakRefTarget" :: Garbage.elemsOf σ (M.field σ r n%"WeakSetData") ++ (K.entriesOf σ r).map fun p => M.field σ p n%"Key").filter K.isTarget

/-- Those of some values that have none of their addresses in a set, each once (`Garbage.others`). -/
def Knowledge.others (K : Knowledge M.toSorts) : List (Value M) → Garbage.Marks M → List (Value M)
  | [], _ => []
  | v :: vs, m => match K.hasAny m v with
    | true => K.others vs m
    | false => v :: K.others vs (m.addAll (K.refs v))

/-- What something alive holds weakly and is not alive (`Garbage.garbage`). -/
def Knowledge.garbage (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) : Option (List (Value M)) :=
  (K.reached home σ roots).map fun f => K.others (f.holders.reverse.flatMap (K.held σ)) f.marks

theorem isTarget_eq (hF : F.Knows K) (v : Value M) : Garbage.isTarget (F.val v) = K.isTarget v := by
  cases v with
  | sym r =>
    show Garbage.isTarget (F.val (.sym r)) = (K.shape r).isNone
    cases h : K.shape r with
    | none => rw [hF.sym h]; rfl
    | some s =>
      have hv := hF.val_has (v := .sym r) h
      revert hv
      generalize F.val (.sym r) = v
      intro hv
      cases hv <;> rfl
  | _ => rfl

theorem elemsOf_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (v : Value M) : Garbage.elemsOf τ (F.val v) = (Garbage.elemsOf σ v).map F.val := by
  cases v with
  | list l => exact h.elems l hR
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem held_val (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : Garbage.held τ (F.addr r) = (K.held σ r).map F.val := by
  unfold Garbage.held Knowledge.held
  have key : ((K.entriesOf σ r).map F.addr).map (fun p => M.field τ p n%"Key") = ((K.entriesOf σ r).map fun p => M.field σ p n%"Key").map F.val := by
    rw [List.map_map, List.map_map]
    exact congrArg (List.map · _) (funext fun p => h.field p _ hR)
  rw [h.field r _ hR, h.field r _ hR, elemsOf_val h hF hR, entriesOf_val h hF hR, key, ← List.map_cons, ← List.map_append, List.filter_map]
  refine congrArg (List.map F.val) (congrArg (List.filter · _) (funext fun v => ?_))
  exact isTarget_eq hF v

theorem others_val (hF : F.Knows K) : ∀ (vs : List (Value M)) {m m' : Garbage.Marks M}, MarksFilled F m m' → Garbage.others (vs.map F.val) m' = (K.others vs m).map F.val
  | [], _, _, _ => rfl
  | v :: vs, m, m', hm => by
    simp only [List.map_cons, Garbage.others, Knowledge.others, hm.hasAny hF, refs_val hF]
    cases K.hasAny m v with
    | true => exact others_val hF vs hm
    | false => simp only [List.map_cons, others_val hF vs (hm.addAll (K.refs v))]

theorem garbage_filled (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (roots : List Ref) {vs : List (Value M)} (hs : K.garbage home σ roots = some vs) :
    Garbage.garbage home τ (roots.map F.addr) = some (vs.map F.val) := by
  unfold Knowledge.garbage at hs
  unfold Garbage.garbage
  cases hg : K.reached home σ roots with
  | none => rw [hg] at hs; cases hs
  | some g =>
    rw [hg] at hs
    cases hs
    obtain ⟨g', hg', hm, hh⟩ := reached_filled h hF hR home roots hg
    rw [hg', Option.map_some, hh, ← List.map_reverse, List.flatMap_map, ← others_val hF _ hm, List.map_flatMap]
    exact congrArg (fun f => some (Garbage.others (List.flatMap f _) _)) (funext fun r => held_val h hF hR r)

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

/-! ## The primitive and the action -/

/-- What a run uses (`Garbage.roots`). -/
def Knowledge.roots (K : Knowledge M.toSorts) (callers : List (Frame M.toSorts)) (context : List Ref) (agent : Ref) : List Ref :=
  agent :: context ++ K.addFrames callers []

theorem roots_val (hF : F.Knows K) (callers : List (Frame M.toSorts)) (context : List Ref) (agent : Ref) :
    Garbage.roots (callers.map F.frame) (context.map F.addr) (F.addr agent) = (K.roots callers context agent).map F.addr := by
  have := addFrames_val hF callers []
  rw [List.map_nil] at this
  unfold Garbage.roots Knowledge.roots
  rw [this, List.map_append, List.map_cons]

/-- The garbage in a new List, where some values are not known (the primitive `garbage`). -/
def Knowledge.listGarbage (K : Knowledge M.toSorts) (E : Env M) (vs : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match vs, M.field σ E.agent n%"Signifier" with
  | [.list held], .enum home => match K.garbage home σ (K.roots E.callers E.context E.agent ++ K.refsOfList (M.elems σ held)) with
    | some vs => Prim.newList vs σ
    | none => .fail unknownFault σ
  | _, _ => .fail unknownFault σ

/-- Takes what was chosen of the garbage, where some values are not known (`Act.takeGarbage`). -/
def Knowledge.takeGarbage (K : Knowledge M.toSorts) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match vs, M.field σ E.agent n%"Signifier" with
  | [.list chosen, .list held, .list registries], .enum home =>
    match K.collect home σ (K.roots E.callers cx E.agent ++ K.refsOfList (M.elems σ held)) (M.elems σ chosen) with
    | some (fgs, σ) => .ok (M.setElems σ registries (M.elems σ registries ++ fgs.map .obj)) cx
    | none => .fail unknownFault σ
  | _, _ => .fail unknownFault σ

/-- spec 020 FR8: the garbage with unknowns is the garbage with any values in their place. -/
theorem listGarbage_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) :
    Alike F R F.val (K.listGarbage E vs σ) (Prim.garbage (F.env E) (vs.map F.val) τ) := by
  unfold Knowledge.listGarbage
  split
  · next held home hs =>
    split
    · next found hg =>
      have hg' := garbage_filled h hF hR home _ hg
      rw [List.map_append, ← refsOfList_val hF, ← roots_val hF, ← h.elems held hR] at hg'
      have hs' : M.field τ (F.env E).agent n%"Signifier" = .enum home := (h.field _ _ hR).trans (by rw [hs]; rfl)
      simp only [List.map_cons, List.map_nil, Filling.val, Machine.Prim.garbage, hs']
      rw [show Garbage.garbage home τ (Garbage.roots (F.env E).callers (F.env E).context (F.env E).agent ++ Val.refsOfList (M.elems τ (F.addr held))) = _ from hg']
      exact newList_alike h hR found
    · exact .fail
  · exact .fail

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
