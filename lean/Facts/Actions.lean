import Facts.Collecting
import Facts.Events
import Facts.Frames
import Facts.Realms

/-!
# Actions

The step primitives that change the store (spec 020 FR2). `Knowledge.act` does one where some values are not known. It does what the machine does when no unknown is in what the action
compares, which is the key of a property, or the elements of a List in which a value is looked for. Otherwise it refuses (spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- Whether what an action compares is known: the key of a property, and each element of a List in which it looks for a value, up to the one that is the same. -/
def Knowledge.clearFor (K : Knowledge M.toSorts) (σ : M.Store) : Action → List (Value M) → Bool
  | .createDataProperty, k :: _ | .createAccessorProperty, k :: _ | .replaceWithAccessor, k :: _ | .replaceWithData, k :: _ | .setAttributes, k :: _
  | .removeOwnProperty, k :: _ => K.clear k
  | .remove, v :: .list r :: more | .replace, v :: .list r :: _ :: more => (K.amongIn (!more.isEmpty) v (M.elems σ r)).isSome
  | _, _ => true

/-- An action does with the unknowns filled in what it did, when what it compares is known. -/
def ActsAlike (a : Action) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Knows K) {E : Env M} {σ τ : M.Store} (_ : R σ τ)
    (vs : List (Value M)) (cx : List Ref), K.clearFor σ a vs = true → AlikeA F R (Act.run a E vs σ cx) (Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr))

/-! ## Property Descriptors -/

theorem flag_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (d : Ref) (f : Name) : Act.flag τ (F.addr d) f = Act.flag σ d f := by
  unfold Act.flag
  rw [h.field d f hR]
  generalize M.field σ d f = v
  by_value v hF

theorem fieldOr_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (d : Ref) (f : Name) (w : LanguageValue M.toSorts) :
    Act.fieldOr τ (F.addr d) f (F.lang w) = (Act.fieldOr σ d f w).map F.lang := by
  unfold Act.fieldOr
  rw [h.field d f hR]
  have hl := F.language? (M.field σ d f)
  revert hl
  generalize M.field σ d f = v
  intro hl
  cases v <;> first
    | rfl
    | exact hl
    | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hl ⊢ <;> exact hl)

theorem fieldOr_undefined (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (d : Ref) (f : Name) :
    Act.fieldOr τ (F.addr d) f .undefined = (Act.fieldOr σ d f .undefined).map F.lang := fieldOr_eq h hF hR d f .undefined

/-- What an attribute says when it is a Boolean, and otherwise what it was. -/
def orBool (v : Value M) (b : Bool) : Bool :=
  match v with
  | .bool b => b
  | _ => b

theorem orBool_eq (hF : F.Knows K) (v : Value M) (b : Bool) : orBool (F.val v) b = orBool v b := by by_value v hF

theorem written_data (σ : M.Store) (d : Ref) (v : LanguageValue M.toSorts) (w e c : Bool) : Act.written σ d (.data v w e c) =
    match (M.field σ d n%"Get").isAbsent && (M.field σ d n%"Set").isAbsent, Act.fieldOr σ d n%"Value" v with
    | true, some v => some (.data v (orBool (M.field σ d n%"Writable") w) (orBool (M.field σ d n%"Enumerable") e) (orBool (M.field σ d n%"Configurable") c))
    | _, _ => none := by
  simp only [Act.written]
  generalize M.field σ d n%"Get" = g, M.field σ d n%"Set" = s, Act.fieldOr σ d n%"Value" v = x
  cases g <;> try rfl
  cases s <;> try rfl
  cases x with
  | none => rfl
  | some x =>
    simp only [Val.isAbsent, Bool.and_self, Option.some.injEq, Property.data.injEq, true_and]
    exact ⟨by cases M.field σ d n%"Writable" <;> rfl, by cases M.field σ d n%"Enumerable" <;> rfl, by cases M.field σ d n%"Configurable" <;> rfl⟩

theorem written_accessor (σ : M.Store) (d : Ref) (g s : LanguageValue M.toSorts) (e c : Bool) : Act.written σ d (.accessor g s e c) =
    match (M.field σ d n%"Value").isAbsent && (M.field σ d n%"Writable").isAbsent, Act.fieldOr σ d n%"Get" g, Act.fieldOr σ d n%"Set" s with
    | true, some g, some s => some (.accessor g s (orBool (M.field σ d n%"Enumerable") e) (orBool (M.field σ d n%"Configurable") c))
    | _, _, _ => none := by
  simp only [Act.written]
  generalize M.field σ d n%"Value" = v, M.field σ d n%"Writable" = w, Act.fieldOr σ d n%"Get" g = x, Act.fieldOr σ d n%"Set" s = y
  cases v <;> try rfl
  cases w <;> try rfl
  cases x with
  | none => cases y <;> rfl
  | some x => cases y with
    | none => rfl
    | some y =>
      simp only [Val.isAbsent, Bool.and_self, Option.some.injEq, Property.accessor.injEq, true_and]
      exact ⟨by cases M.field σ d n%"Enumerable" <;> rfl, by cases M.field σ d n%"Configurable" <;> rfl⟩

theorem written_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (d : Ref) (p : Property M.toSorts) :
    Act.written τ (F.addr d) (F.property p) = (Act.written σ d p).map F.property := by
  cases p with
  | data v w e c =>
    simp only [Filling.property, written_data, fieldOr_eq h hF hR, h.field d _ hR, orBool_eq hF, F.isAbsent_val]
    cases (M.field σ d n%"Get").isAbsent && (M.field σ d n%"Set").isAbsent <;> cases Act.fieldOr σ d n%"Value" v <;> rfl
  | accessor g s e c =>
    simp only [Filling.property, written_accessor, fieldOr_eq h hF hR, h.field d _ hR, orBool_eq hF, F.isAbsent_val]
    cases (M.field σ d n%"Value").isAbsent && (M.field σ d n%"Writable").isAbsent <;> cases Act.fieldOr σ d n%"Get" g <;>
      cases Act.fieldOr σ d n%"Set" s <;> rfl

/-! ## Lists -/

/-- The elements without the first one that is the same as a value, when it is known which one that is. -/
theorem without_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)}, (K.amongIn byValue v ws).isSome = true →
    Act.without (sameIn byValue (F.val v)) (ws.map F.val) = (Act.without (sameIn byValue v) ws).map F.val
  | [], _ => rfl
  | w :: ws, hk => by
    unfold Knowledge.amongIn at hk
    cases hs : K.sameIn byValue v w with
    | none => simp only [hs] at hk; cases hk
    | some b =>
      simp only [List.map_cons, Act.without, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
      cases b with
      | true => rfl
      | false => simp only [hs] at hk; simp only [List.map_cons, without_eq hF hk]

/-- Where that element is. -/
theorem positionIn_eq (hF : F.Knows K) {byValue : Bool} {v : Value M} : ∀ {ws : List (Value M)} (i : Nat), (K.amongIn byValue v ws).isSome = true →
    positionIn (sameIn byValue (F.val v)) i (ws.map F.val) = positionIn (sameIn byValue v) i ws
  | [], _, _ => rfl
  | w :: ws, i, hk => by
    unfold Knowledge.amongIn at hk
    cases hs : K.sameIn byValue v w with
    | none => simp only [hs] at hk; cases hk
    | some b =>
      simp only [List.map_cons, positionIn, Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
      cases b with
      | true => rfl
      | false => simp only [hs] at hk; exact positionIn_eq hF (i + 1) hk

theorem inserted_map (v : Value M) : ∀ (i : Nat) (ws : List (Value M)), Act.inserted (F.val v) i (ws.map F.val) = (Act.inserted v i ws).map (List.map F.val)
  | 0, ws => rfl
  | _ + 1, [] => rfl
  | i + 1, w :: ws => by
    simp only [List.map_cons, Act.inserted, inserted_map v i ws]
    cases Act.inserted v i ws <;> rfl

theorem insertByKey_map (k : List Nat) (v : Value M) : ∀ ws : List (List Nat × Value M),
    Prim.insertByKey k (F.val v) (ws.map fun p => (p.1, F.val p.2)) = (Prim.insertByKey k v ws).map fun p => (p.1, F.val p.2)
  | [] => rfl
  | (j, w) :: ws => by
    simp only [List.map_cons, Prim.insertByKey, insertByKey_map k v ws]
    cases Prim.lexLe j k <;> rfl

/-- A key that was found is no unknown. -/
theorem keyUnits_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {k : List Nat} (hk : Act.keyUnits σ v = some k) : Act.keyUnits τ (F.val v) = some k := by
  cases v with
  | record r =>
    show (match M.field τ (F.addr r) n%"Key" with | .str s => some (M.strUnits s) | _ => none) = some k
    have hk : (match M.field σ r n%"Key" with | .str s => some (M.strUnits s) | _ => none) = some k := hk
    rw [h.field r _ hR]
    revert hk
    cases M.field σ r n%"Key" <;> intro hk <;> first | exact hk | (cases hk; done)
  | _ => cases hk

theorem sortedByKey_sound (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)} {sorted : List (List Nat × Value M)} {ws : List (Value M)},
    Act.sortedByKey σ vs sorted = some ws → Act.sortedByKey τ (vs.map F.val) (sorted.map fun p => (p.1, F.val p.2)) = some (ws.map F.val)
  | [], sorted, ws, hs => by cases hs; simp only [List.map_nil, Act.sortedByKey, List.map_map]; rfl
  | v :: vs, sorted, ws, hs => by
    unfold Act.sortedByKey at hs
    split at hs
    · next k hk =>
      simp only [List.map_cons, Act.sortedByKey, keyUnits_sound h hR hk, insertByKey_map]
      exact sortedByKey_sound h hR hs
    · cases hs

/-! ## Objects and execution contexts -/

theorem setMethods_keeps (h : Fills M F R) (o : Ref) : ∀ (ms : List (Name × AlgId)) {σ τ : M.Store}, R σ τ → R (Act.setFields o ms σ) (Act.setFields (F.addr o) ms τ)
  | [], _, _, hR => hR
  | (m, a) :: ms, _, _, hR => setMethods_keeps h o ms (h.setField o m (.alg a) hR)

/-- What names a field is no unknown. -/
theorem fieldName_sound {n : Value M} {f : Name} (hn : Prim.fieldName n = some f) : Prim.fieldName (F.val n) = some f := by
  cases n <;> first | exact hn | (cases hn; done)

theorem contextDepth_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (cx : List Ref) : Act.contextDepth τ (cx.map F.addr) = Act.contextDepth σ cx := by
  unfold Act.contextDepth
  rw [depth?_eq h hF hR, List.length_map]

theorem forgetDepth_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (cx : List Ref) : R (Act.forgetDepth σ cx) (Act.forgetDepth τ (cx.map F.addr)) := by
  cases cx with
  | nil => exact hR
  | cons c cs =>
    have hd := depth?_eq h hF hR (c :: cs)
    simp only [List.map_cons] at hd ⊢
    simp only [Act.forgetDepth, hd]
    cases Act.depth? σ (c :: cs) with
    | none => exact hR
    | some n => exact h.setField c _ .absent hR

/-! ## Each action -/

/-- `cases` on what an action looks at in its arguments and in the stack, up to `n` values one after the other. Where it fails, there is nothing to show. -/
macro "act_cases" n:num : tactic => `(tactic| (
  peel $n
  all_goals try exact .fail))
/-- The same for all that it looks at. -/
macro "act_cases" : tactic => `(tactic| act_cases 12)

namespace Acts

/-! ### Lists -/

theorem append : ActsAlike (M := M) .append := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next v r => exact .ok (h.push r v hR)

theorem appendAll : ActsAlike (M := M) .appendAll := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next s r =>
  have := h.setElems r (M.elems σ r ++ M.elems σ s) hR
  rw [List.map_append, ← h.elems r hR, ← h.elems s hR] at this
  exact .ok this

theorem prepend : ActsAlike (M := M) .prepend := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next v r =>
  have := h.setElems r (v :: M.elems σ r) hR
  rw [List.map_cons, ← h.elems r hR] at this
  exact .ok this

theorem insertAt : ActsAlike (M := M) .insertAt := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next v r i =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.insertAt, h.elems r hR, inserted_map]
  cases Act.inserted v i (M.elems σ r) with
  | none => exact .fail
  | some ws => exact .ok (h.setElems r ws hR)

theorem remove : ActsAlike (M := M) .remove := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases
  next v more r =>
  simp only [List.map_cons, Filling.val, Act.run, Act.remove, h.elems r hR, List.isEmpty_map, without_eq hF hk]
  exact .ok (h.setElems r _ hR)

theorem removeFirst : ActsAlike (M := M) .removeFirst := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeFirst, h.elem r 0 hR]
  cases M.elem σ r 0 with
  | none => exact .fail
  | some _ => exact .ok (h.removeFirst r hR)

theorem removeLast : ActsAlike (M := M) .removeLast := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeLast, h.elems r hR]
  cases M.elems σ r with
  | nil => exact .fail
  | cons v vs =>
    have := h.setElems r (v :: vs).dropLast hR
    rw [List.map_dropLast] at this
    exact .ok this

theorem replace : ActsAlike (M := M) .replace := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases 4
  next v r w more =>
  have of (E : Env M) (v : Value M) (r : Ref) (w : Value M) (more : List (Value M)) (σ : M.Store) (cx : List Ref) :
      Act.run .replace E (v :: .list r :: w :: more) σ cx = match positionIn (sameIn (!more.isEmpty) v) 0 (M.elems σ r) with
        | some i => .ok (M.setElem σ r i w) cx
        | none => .ok σ cx := by
    cases more with
    | nil =>
      show (match positionOf v r 0 σ with | (some i, σ) => Acted.ok (M.setElem σ r i w) cx | (none, σ) => .ok σ cx) = _
      unfold positionOf
      rw [List.drop_zero]
      show (match (positionIn (isSame v) 0 (M.elems σ r), σ) with | (some i, σ) => Acted.ok (M.setElem σ r i w) cx | (none, σ) => .ok σ cx) =
        match positionIn (isSame v) 0 (M.elems σ r) with | some i => .ok (M.setElem σ r i w) cx | none => .ok σ cx
      cases positionIn (isSame v) 0 (M.elems σ r) <;> rfl
    | cons x xs =>
      show (match (positionIn (isSameByValue v) 0 (M.elems σ r), σ) with | (some i, σ) => Acted.ok (M.setElem σ r i w) cx | (none, σ) => .ok σ cx) =
        match positionIn (isSameByValue v) 0 (M.elems σ r) with | some i => .ok (M.setElem σ r i w) cx | none => .ok σ cx
      cases positionIn (isSameByValue v) 0 (M.elems σ r) <;> rfl
  simp only [List.map_cons, Filling.val, of, h.elems r hR, List.isEmpty_map, positionIn_eq hF 0 hk]
  cases positionIn (sameIn (!more.isEmpty) v) 0 (M.elems σ r) with
  | none => exact .ok hR
  | some i => exact .ok (h.setElem r i w hR)

theorem sortByKey : ActsAlike (M := M) .sortByKey := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.sortByKey, h.elems r hR]
  cases hs : Act.sortedByKey σ (M.elems σ r) [] with
  | none => exact .fail
  | some ws =>
    rw [show Act.sortedByKey τ ((M.elems σ r).map F.val) [] = some (ws.map F.val) from sortedByKey_sound h hR hs]
    exact .ok (h.setElems r ws hR)

/-! ### Objects -/

/-- An object has the ordinary internal methods already. -/
theorem setOrdinaryMethods : ActsAlike (M := M) .setOrdinaryMethods := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  exact .ok hR

theorem setMethodsOf : ActsAlike (M := M) .setMethodsOf := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next o kind =>
  show AlikeA F R (match E.prog.objects.find? kind with | some ms => .ok (Act.setFields o (ms.filter fun (m, _) => Act.isEssential m) σ) cx | none => .fail (.unsupported kind) σ)
    (match E.prog.objects.find? kind with | some ms => .ok (Act.setFields (F.addr o) (ms.filter fun (m, _) => Act.isEssential m) τ) (cx.map F.addr) | none => .fail (.unsupported kind) τ)
  cases E.prog.objects.find? kind with
  | none => exact .fail
  | some ms => exact .ok (setMethods_keeps h o _ hR)

theorem setInternalMethod : ActsAlike (M := M) .setInternalMethod := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next o m a => exact .ok (h.setField o m (.alg a) hR)

theorem createDataProperty : ActsAlike (M := M) .createDataProperty := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases 6
  next k o d =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.createDataProperty, hF.key? (v := k) hk, fieldOr_undefined h hF hR, flag_eq h hF hR]
  cases k.key? with
  | none => exact .fail
  | some k => cases Act.fieldOr σ d n%"Value" .undefined with
    | none => exact .fail
    | some x => exact .ok (h.setProp o k (.data x _ _ _) hR)

theorem createAccessorProperty : ActsAlike (M := M) .createAccessorProperty := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases 6
  next k o d =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.createAccessorProperty, hF.key? (v := k) hk, fieldOr_undefined h hF hR, flag_eq h hF hR]
  cases k.key? with
  | none => exact .fail
  | some k => cases Act.fieldOr σ d n%"Get" .undefined with
    | none => exact .fail
    | some g => cases Act.fieldOr σ d n%"Set" .undefined with
      | none => exact .fail
      | some s => exact .ok (h.setProp o k (.accessor g s _ _) hR)

theorem replaceWithAccessor : ActsAlike (M := M) .replaceWithAccessor := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases 10
  next k o c e d =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.replaceWithAccessor, hF.key? (v := k) hk, fieldOr_undefined h hF hR]
  cases k.key? with
  | none => exact .fail
  | some k => cases Act.fieldOr σ d n%"Get" .undefined with
    | none => exact .fail
    | some g => cases Act.fieldOr σ d n%"Set" .undefined with
      | none => exact .fail
      | some s => exact .ok (h.setProp o k (.accessor g s e c) hR)

theorem replaceWithData : ActsAlike (M := M) .replaceWithData := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases 10
  next k o c e d =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.replaceWithData, hF.key? (v := k) hk, fieldOr_undefined h hF hR, flag_eq h hF hR]
  cases k.key? with
  | none => exact .fail
  | some k => cases Act.fieldOr σ d n%"Value" .undefined with
    | none => exact .fail
    | some x => exact .ok (h.setProp o k (.data x _ e c) hR)

theorem setAttributes : ActsAlike (M := M) .setAttributes := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases 6
  next k o d =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setAttributes, hF.key? (v := k) hk]
  cases k.key? with
  | none => exact .fail
  | some k =>
    simp only [Option.map_some, h.prop o k hR]
    cases M.prop σ o k with
    | none => exact .fail
    | some p =>
      simp only [Option.map_some, written_eq h hF hR]
      cases Act.written σ d p with
      | none => exact .fail
      | some q => exact .ok (h.setProp o k q hR)

theorem removeOwnProperty : ActsAlike (M := M) .removeOwnProperty := by
  intro F K R h hF E σ τ hR vs cx hk
  act_cases 4
  next k o =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeOwnProperty, hF.key? (v := k) hk]
  cases k.key? with
  | none => exact .fail
  | some k => exact .ok (h.removeProp o k hR)

theorem setFieldNamed : ActsAlike (M := M) .setFieldNamed := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases 5
  next n v r =>
    simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setFieldNamed]
    cases hn : Prim.fieldName n with
    | none => exact .fail
    | some f =>
      rw [fieldName_sound hn]
      simp only [h.field r f hR, isThere_eq]
      cases isThere (M.field σ r f) with
      | true => exact .ok (h.setField r f v hR)
      | false => exact .fail
  next n v r =>
    simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setFieldNamed]
    cases hn : Prim.fieldName n with
    | none => exact .fail
    | some f => rw [fieldName_sound hn]; exact .ok (h.setField r f v hR)

theorem removeField : ActsAlike (M := M) .removeField := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next r f => exact .ok (h.setField r f .absent hR)

/-! ### Environments -/

theorem createMutable : ActsAlike (M := M) .createMutable := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next env n b => exact .ok (h.setBinding env n (.uninitialized true false b) hR)

theorem createImmutable : ActsAlike (M := M) .createImmutable := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next env n b => exact .ok (h.setBinding env n (.uninitialized false b false) hR)

theorem setBoundValue : ActsAlike (M := M) .setBoundValue := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases 6
  next env n x =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.setBoundValue, h.binding env n hR, F.language?]
  cases x.language? with
  | none => cases M.binding σ env n with
    | none => exact .fail
    | some b => cases b <;> exact .fail
  | some x => cases M.binding σ env n with
    | none => exact .fail
    | some b => cases b with
      | direct u m s d => exact .ok (h.setBinding env n (.direct x m s d) hR)
      | uninitialized m s d => exact .ok (h.setBinding env n (.direct x m s d) hR)
      | indirect a b => exact .fail

theorem recordInitialized : ActsAlike (M := M) .recordInitialized := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next env n =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.recordInitialized, h.binding env n hR]
  cases M.binding σ env n with
  | none => exact .fail
  | some b => cases b <;> first | exact .fail | exact .ok hR

theorem removeBinding : ActsAlike (M := M) .removeBinding := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next env n => exact .ok (h.removeBinding env n hR)

theorem createIndirect : ActsAlike (M := M) .createIndirect := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next env n m n' => exact .ok (h.setBinding env n (.indirect m n') hR)

/-! ### Execution contexts -/

theorem pushContext : ActsAlike (M := M) .pushContext := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases 3
  next c =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.pushContext, depth?_eq h hF hR]
  cases Act.depth? σ cx with
  | none => exact AlikeA.ok (cx := c :: cx) hR
  | some n => exact AlikeA.ok (cx := c :: cx) (h.setField c _ (.math (.int (.ofNat (n + 1)))) hR)

theorem restoreContext : ActsAlike (M := M) .restoreContext := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next a b c d cx =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.restoreContext, F.beq_addr]
  cases Nat.beq a c && Nat.beq b d with
  | true => exact AlikeA.ok (cx := d :: cx) (forgetDepth_alike h hF hR (c :: d :: cx))
  | false => exact .fail

theorem removeContext : ActsAlike (M := M) .removeContext := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next a c cx =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.removeContext, F.beq_addr]
  cases Nat.beq a c with
  | true => exact .ok (forgetDepth_alike h hF hR (c :: cx))
  | false => exact .fail

theorem suspend : ActsAlike (M := M) .suspend := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  exact .ok hR

theorem setComponent : ActsAlike (M := M) .setComponent := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next c f v => exact .ok (h.setField c f v hR)

theorem initializeContext : ActsAlike (M := M) .initializeContext := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  exact .ok hR

theorem setResumption : ActsAlike (M := M) .setResumption := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases 5
  next c a cs =>
  simp only [List.map_cons, List.map_nil, Filling.val, F.vals_eq, Act.run, Act.setResumption]
  show AlikeA F R _ (match E.prog.def? a with | some (.proc q) => _ | _ => _)
  cases E.prog.def? a with
  | none => exact .fail
  | some d => cases d with
    | host => exact .fail
    | proc q =>
      have hb := bindArgs_alike h false q.params cs hR
      simp only
      revert hb
      generalize bindArgs false q.params cs σ = x, bindArgs false q.params (cs.map F.val) τ = y
      intro hb
      cases hb with
      | fail => exact .fail
      | @ok vs σ τ hR =>
        have := h.setSuspended c [.alg q.id 0 (initialLocals vs q.size) 0] hR
        simp only [Act.startOf, initialLocals_eq]
        exact .ok this

theorem replaceEvaluation : ActsAlike (M := M) .replaceEvaluation := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next t f a cs =>
  have := h.setField t (evaluationOf f) (.closure a cs) hR
  exact .ok this

theorem resumeTopContext : ActsAlike (M := M) .resumeTopContext := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next c cx => exact AlikeA.ok (cx := c :: cx) hR

theorem discardResources : ActsAlike (M := M) .discardResources := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next => exact .ok hR
  next c cx =>
  simp only [List.map_nil, List.map_cons, Act.run, Act.discardResources]
  cases M.limits.tailCalls with
  | false => exact AlikeA.ok (cx := c :: cx) hR
  | true =>
    have hd := contextDepth_eq h hF hR (c :: cx)
    rw [List.map_cons] at hd
    simp only [hd]
    exact AlikeA.ok (cx := c :: cx) (h.setField c _ (.bool true) (h.setField c _ (.math (.int (.ofNat _))) hR))

/-! ### Data Blocks and Memory events -/

theorem zeroBytes : ActsAlike (M := M) .zeroBytes := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next r =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.zeroBytes, h.length r hR]
  have := h.setElems r (List.replicate (M.length σ r) (Prim.nat 0)) hR
  rw [List.map_replicate] at this
  exact .ok this

theorem storeBytes : ActsAlike (M := M) .storeBytes := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next bytes r i =>
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.storeBytes, h.elems bytes hR, h.length _ hR, natsOf_eq]
  cases natsOf (M.elems σ bytes) with
  | none => exact .fail
  | some _ => cases Nat.ble (i + M.length σ bytes) (M.length σ r) with
    | false => exact .fail
    | true => exact .ok (storeElems_keeps h r i _ hR)

theorem addEvent : ActsAlike (M := M) .addEvent := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next e events =>
  have hr : M.field τ (F.env E).agent n%"EventsRecord" = F.val (M.field σ E.agent n%"EventsRecord") := h.field _ _ hR
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.addEvent, hr]
  cases M.field σ E.agent n%"EventsRecord" with
  | record record =>
    have ha := add_alike h hF hR record events e
    simp only [Filling.val]
    cases hs : Memory.add record events e σ with
    | error => exact .fail
    | ok σ' => obtain ⟨τ', ht, hR'⟩ := ha σ' hs; rw [ht]; exact .ok hR'
  | _ => exact .fail

theorem addSynchronization : ActsAlike (M := M) .addSynchronization := by
  rintro F K R h hF E σ τ hR vs cx -
  act_cases
  next pair pairs =>
  have hr : M.field τ (F.env E).agent n%"EventsRecord" = F.val (M.field σ E.agent n%"EventsRecord") := h.field _ _ hR
  simp only [List.map_cons, List.map_nil, Filling.val, Act.run, Act.addSynchronization, hr]
  cases M.field σ E.agent n%"EventsRecord" with
  | record record =>
    simp only [Filling.val, h.elem pair 0 hR]
    cases M.elem σ pair 0 with
    | none => exact .fail
    | some v => cases v with
      | record s =>
        simp only [Option.map_some, Filling.val, accessOf_eq h hF hR]
        exact .ok (h.push pairs (.list pair) (follow_keeps h hF hR record _))
      | _ => exact .fail
  | _ => exact .fail

/-! ### Calls -/

/-- Lowering makes calls of four actions, so they have no meaning as a step. The machine stops there, and this says nothing of them. -/
theorem lowered {a : Action} (ha : Act.run (M := M) a = Act.lowered) : ActsAlike (M := M) a := by
  rintro F K R h hF E σ τ hR vs cx -
  rw [ha]
  exact .fail

end Acts

/-! ## All of them -/

/-- Does an action as the machine does it, when what it compares is known. -/
def Knowledge.actClear (K : Knowledge M.toSorts) (a : Action) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match K.clearFor σ a vs with
  | true => Act.run a E vs σ cx
  | false => .fail unknownFault σ

/-- Does an action where some values are not known. -/
def Knowledge.act (K : Knowledge M.toSorts) (a : Action) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match a with
  | .createIntrinsics => K.createIntrinsics E vs σ cx
  | .takeGarbage => K.takeGarbage E vs σ cx
  | a => K.actClear a E vs σ cx

theorem actClear_alike {a : Action} (ha : ActsAlike (M := M) a) (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.actClear a E vs σ cx) (Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  unfold Knowledge.actClear
  split
  · next hk => exact ha h hF hR vs cx hk
  · exact .fail

/-- spec 025 FR2: what an action does with unknowns is what it does with any values in their place. -/
theorem act_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (a : Action) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.act a E vs σ cx) (Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  cases a with
  | createIntrinsics => exact createIntrinsics_alike h hF hR vs cx
  | takeGarbage => exact takeGarbage_alike h hF hR vs cx
  | enterCriticalSection => exact actClear_alike (Acts.lowered (a := .enterCriticalSection) rfl) h hF hR vs cx
  | leaveCriticalSection => exact actClear_alike (Acts.lowered (a := .leaveCriticalSection) rfl) h hF hR vs cx
  | suspendAgent => exact actClear_alike (Acts.lowered (a := .suspendAgent) rfl) h hF hR vs cx
  | wakeAgent => exact actClear_alike (Acts.lowered (a := .wakeAgent) rfl) h hF hR vs cx
  | append => exact actClear_alike Acts.append h hF hR vs cx
  | appendAll => exact actClear_alike Acts.appendAll h hF hR vs cx
  | prepend => exact actClear_alike Acts.prepend h hF hR vs cx
  | insertAt => exact actClear_alike Acts.insertAt h hF hR vs cx
  | remove => exact actClear_alike Acts.remove h hF hR vs cx
  | removeFirst => exact actClear_alike Acts.removeFirst h hF hR vs cx
  | removeLast => exact actClear_alike Acts.removeLast h hF hR vs cx
  | replace => exact actClear_alike Acts.replace h hF hR vs cx
  | sortByKey => exact actClear_alike Acts.sortByKey h hF hR vs cx
  | setOrdinaryMethods => exact actClear_alike Acts.setOrdinaryMethods h hF hR vs cx
  | setMethodsOf => exact actClear_alike Acts.setMethodsOf h hF hR vs cx
  | setInternalMethod => exact actClear_alike Acts.setInternalMethod h hF hR vs cx
  | createDataProperty => exact actClear_alike Acts.createDataProperty h hF hR vs cx
  | createAccessorProperty => exact actClear_alike Acts.createAccessorProperty h hF hR vs cx
  | replaceWithAccessor => exact actClear_alike Acts.replaceWithAccessor h hF hR vs cx
  | replaceWithData => exact actClear_alike Acts.replaceWithData h hF hR vs cx
  | setAttributes => exact actClear_alike Acts.setAttributes h hF hR vs cx
  | removeOwnProperty => exact actClear_alike Acts.removeOwnProperty h hF hR vs cx
  | setFieldNamed => exact actClear_alike Acts.setFieldNamed h hF hR vs cx
  | removeField => exact actClear_alike Acts.removeField h hF hR vs cx
  | createMutable => exact actClear_alike Acts.createMutable h hF hR vs cx
  | createImmutable => exact actClear_alike Acts.createImmutable h hF hR vs cx
  | setBoundValue => exact actClear_alike Acts.setBoundValue h hF hR vs cx
  | recordInitialized => exact actClear_alike Acts.recordInitialized h hF hR vs cx
  | removeBinding => exact actClear_alike Acts.removeBinding h hF hR vs cx
  | createIndirect => exact actClear_alike Acts.createIndirect h hF hR vs cx
  | pushContext => exact actClear_alike Acts.pushContext h hF hR vs cx
  | restoreContext => exact actClear_alike Acts.restoreContext h hF hR vs cx
  | removeContext => exact actClear_alike Acts.removeContext h hF hR vs cx
  | suspend => exact actClear_alike Acts.suspend h hF hR vs cx
  | setComponent => exact actClear_alike Acts.setComponent h hF hR vs cx
  | initializeContext => exact actClear_alike Acts.initializeContext h hF hR vs cx
  | setResumption => exact actClear_alike Acts.setResumption h hF hR vs cx
  | replaceEvaluation => exact actClear_alike Acts.replaceEvaluation h hF hR vs cx
  | resumeTopContext => exact actClear_alike Acts.resumeTopContext h hF hR vs cx
  | discardResources => exact actClear_alike Acts.discardResources h hF hR vs cx
  | zeroBytes => exact actClear_alike Acts.zeroBytes h hF hR vs cx
  | storeBytes => exact actClear_alike Acts.storeBytes h hF hR vs cx
  | addEvent => exact actClear_alike Acts.addEvent h hF hR vs cx
  | addSynchronization => exact actClear_alike Acts.addSynchronization h hF hR vs cx

end Facts
