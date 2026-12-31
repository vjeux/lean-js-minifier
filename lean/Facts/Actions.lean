import Facts.Frames

/-!
# Actions

The step primitives that change the store (spec 020 FR2). `acts` lists those with a proof, and the others are refused.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- An action does with the unknowns filled in what it did, when none of its arguments that it looks at is unknown. -/
def ActsAlike (f : Env M → List (Value M) → M.Store → List Ref → Acted M) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Knows K) {E : Env M} {σ τ : M.Store} (_ : R σ τ)
    (vs : List (Value M)) (cx : List Ref), AlikeA F R (f E vs σ cx) (f (F.env E) (vs.map F.val) τ (cx.map F.addr))

/-- The same, when the first argument is a key that has no unknown in it. -/
def ActsAlikeWithKey (f : Env M → List (Value M) → M.Store → List Ref → Acted M) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Knows K) {E : Env M} {σ τ : M.Store} (_ : R σ τ)
    (vs : List (Value M)) (cx : List Ref), (∀ k ∈ vs.head?, K.clear k = true) → AlikeA F R (f E vs σ cx) (f (F.env E) (vs.map F.val) τ (cx.map F.addr))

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

namespace Acts

/-- Ends a case in which the arguments are not what the sentence speaks of, or the action does nothing. -/
macro "act_other" hR:ident : tactic => `(tactic| first
  | exact .fail
  | exact .ok $hR)

theorem one {f : Env M → List (Value M) → M.Store → List Ref → Acted M} (hf : ∀ E vs σ cx, f E vs σ cx = match vs with | [.record _] => .ok σ cx | _ => Act.badArgs σ) :
    ActsAlike f := by
  intro F K R h hF E σ τ hR vs cx
  rw [hf, hf]
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v <;> act_other hR

theorem initializeContext : ActsAlike (M := M) Act.initializeContext := one fun _ vs _ _ => by rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> first | rfl | (cases v <;> rfl)
theorem suspend : ActsAlike (M := M) Act.suspend := one fun _ vs _ _ => by rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> first | rfl | (cases v <;> rfl)

theorem setOrdinaryMethods : ActsAlike (M := M) Act.setOrdinaryMethods := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v <;> act_other hR

theorem pushContext : ActsAlike (M := M) Act.pushContext := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · cases v with
    | record c =>
      simp only [List.map_cons, List.map_nil, Filling.val, Act.pushContext, depth?_eq h hF hR]
      cases Act.depth? σ cx with
      | none => exact AlikeA.ok (cx := c :: cx) hR
      | some n => exact AlikeA.ok (cx := c :: cx) (h.setField c _ (.math (.int (.ofNat (n + 1)))) hR)
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> act_other hR

theorem removeContext : ActsAlike (M := M) Act.removeContext := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · cases v with
    | record a =>
      cases cx with
      | nil => exact .fail
      | cons c cx =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.removeContext, F.beq_addr]
        cases Nat.beq a c with
        | true => exact .ok (forgetDepth_alike h hF hR (c :: cx))
        | false => exact .fail
    | sym r => cases cx <;> act_other hR
    | _ => cases cx <;> exact .fail
  · cases v <;> cases cx <;> act_other hR

theorem restoreContext : ActsAlike (M := M) Act.restoreContext := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v with
    | record a => cases w with
      | record b =>
        rcases cx with _ | ⟨c, _ | ⟨d, cx⟩⟩
        · exact .fail
        · exact .fail
        · simp only [List.map_cons, List.map_nil, Filling.val, Act.restoreContext, F.beq_addr]
          cases Nat.beq a c && Nat.beq b d with
          | true => exact AlikeA.ok (cx := d :: cx) (forgetDepth_alike h hF hR (c :: d :: cx))
          | false => exact .fail
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

theorem setComponent : ActsAlike (M := M) Act.setComponent := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v <;> cases w <;> act_other hR
  · cases v with
    | record c => cases w with
      | enum f => exact .ok (h.setField c f x hR)
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

theorem setInternalMethod : ActsAlike (M := M) Act.setInternalMethod := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v <;> cases w <;> act_other hR
  · cases v with
    | obj o => cases w with
      | enum m => cases x with
        | alg a => exact .ok (h.setField o m (.alg a) hR)
        | sym r => act_other hR
        | _ => exact .fail
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> cases x <;> act_other hR

theorem createMutable : ActsAlike (M := M) Act.createMutable := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v <;> cases w <;> act_other hR
  · cases v with
    | record env => cases w with
      | str n => cases x with
        | bool b => exact .ok (h.setBinding env n (.uninitialized true false b) hR)
        | sym r => act_other hR
        | _ => exact .fail
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> cases x <;> act_other hR

theorem recordInitialized : ActsAlike (M := M) Act.recordInitialized := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v with
    | record env => cases w with
      | str n =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.recordInitialized, h.binding env n hR]
        cases M.binding σ env n with
        | none => exact .fail
        | some b => cases b <;> first | exact .fail | exact .ok hR
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

theorem setBoundValue : ActsAlike (M := M) Act.setBoundValue := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v <;> cases w <;> act_other hR
  · cases v with
    | record env => cases w with
      | str n =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.setBoundValue, h.binding env n hR, F.language?]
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
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

theorem createDataProperty : ActsAlikeWithKey (M := M) Act.createDataProperty := by
  intro F K R h hF E σ τ hR vs cx hk
  rcases vs with _ | ⟨k, _ | ⟨v, _ | ⟨w, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · exact .fail
  · cases v <;> act_other hR
  · cases v with
    | obj o => cases w with
      | record d =>
        have hv := fieldOr_eq h hF hR d n%"Value" (.undefined)
        rw [show F.lang (.undefined : LanguageValue M.toSorts) = .undefined from rfl] at hv
        simp only [List.map_cons, List.map_nil, Filling.val, Act.createDataProperty, hF.key? (hk _ rfl), hv, flag_eq h hF hR]
        cases k.key? with
        | none => cases Act.fieldOr σ d n%"Value" .undefined <;> exact .fail
        | some k => cases Act.fieldOr σ d n%"Value" .undefined with
          | none => exact .fail
          | some x => exact .ok (h.setProp o k (.data x _ _ _) hR)
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

theorem setAttributes : ActsAlikeWithKey (M := M) Act.setAttributes := by
  intro F K R h hF E σ τ hR vs cx hk
  rcases vs with _ | ⟨k, _ | ⟨v, _ | ⟨w, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · exact .fail
  · cases v <;> act_other hR
  · cases v with
    | obj o => cases w with
      | record d =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.setAttributes, hF.key? (hk _ rfl)]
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
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

theorem setResumption : ActsAlike (M := M) Act.setResumption := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail
  · cases v <;> act_other hR
  · cases v with
    | record c => cases w with
      | closure a cs =>
        simp only [List.map_cons, List.map_nil, Filling.val, F.vals_eq, Act.setResumption]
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
      | sym r => act_other hR
      | _ => exact .fail
    | sym r => act_other hR
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

theorem append : ActsAlike (M := M) Act.append := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail
  · exact .fail
  · cases w with
    | list r => exact .ok (h.push r v hR)
    | _ => exact .fail
  · cases w <;> exact .fail

theorem inserted_map (v : Value M) : ∀ (i : Nat) (ws : List (Value M)), Act.inserted (F.val v) i (ws.map F.val) = (Act.inserted v i ws).map (List.map F.val)
  | 0, ws => rfl
  | _ + 1, [] => rfl
  | i + 1, w :: ws => by
    simp only [List.map_cons, Act.inserted, inserted_map v i ws]
    cases Act.inserted v i ws <;> rfl

theorem insertAt : ActsAlike (M := M) Act.insertAt := by
  intro F K R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · exact .fail
  · cases w <;> exact .fail
  · cases w with
    | list r => cases x with
      | math a => cases a with
        | int n => cases n with
          | ofNat i =>
            simp only [List.map_cons, List.map_nil, Filling.val, Act.insertAt, h.elems r hR, inserted_map]
            cases Act.inserted v i (M.elems σ r) with
            | none => exact .fail
            | some ws => exact .ok (h.setElems r ws hR)
          | negSucc n => exact .fail
        | _ => exact .fail
      | _ => exact .fail
    | _ => exact .fail
  · cases w <;> first | exact .fail | (cases x <;> first | exact .fail | (rename_i a; cases a <;> first | exact .fail | (rename_i n; cases n <;> exact .fail)))

theorem createAccessorProperty : ActsAlikeWithKey (M := M) Act.createAccessorProperty := by
  intro F K R h hF E σ τ hR vs cx hk
  rcases vs with _ | ⟨k, _ | ⟨v, _ | ⟨w, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail
  · exact .fail
  · cases v <;> act_other hR
  · cases v with
    | obj o => cases w with
      | record d =>
        have hv (f : Name) := fieldOr_eq h hF hR d f (.undefined)
        rw [show F.lang (.undefined : LanguageValue M.toSorts) = .undefined from rfl] at hv
        simp only [List.map_cons, List.map_nil, Filling.val, Act.createAccessorProperty, hF.key? (hk _ rfl), hv, flag_eq h hF hR]
        cases k.key? with
        | none => cases Act.fieldOr σ d n%"Get" .undefined <;> cases Act.fieldOr σ d n%"Set" .undefined <;> exact .fail
        | some k => cases Act.fieldOr σ d n%"Get" .undefined with
          | none => cases Act.fieldOr σ d n%"Set" .undefined <;> exact .fail
          | some g => cases Act.fieldOr σ d n%"Set" .undefined with
            | none => exact .fail
            | some s => exact .ok (h.setProp o k (.accessor g s _ _) hR)
      | _ => exact .fail
    | _ => exact .fail
  · cases v <;> cases w <;> act_other hR

end Acts

/-- The actions with a proof. -/
def acts : Action → Bool
  | .append | .createAccessorProperty | .createDataProperty | .createMutable | .initializeContext | .insertAt | .pushContext | .recordInitialized | .removeContext | .restoreContext | .setAttributes
  | .setBoundValue | .setComponent | .setInternalMethod | .setOrdinaryMethods | .setResumption | .suspend => true
  | _ => false

/-- The actions whose first argument is a key. -/
def takesKey : Action → Bool
  | .createAccessorProperty | .createDataProperty | .setAttributes => true
  | _ => false

/-- Whether an action can be done: it has a proof, and its key, if it takes one, has no unknown in it. -/
def Knowledge.acts (K : Knowledge M.toSorts) (a : Action) (vs : List (Value M)) : Bool :=
  Facts.acts a && (!takesKey a || match vs with | k :: _ => K.clear k | [] => true)

theorem act_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {a : Action} {vs : List (Value M)} (ha : K.acts a vs = true) (cx : List Ref) :
    AlikeA F R (Act.run a E vs σ cx) (Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  simp only [Knowledge.acts, Bool.and_eq_true] at ha
  obtain ⟨ha, hk⟩ := ha
  have key : takesKey a = true → ∀ k ∈ vs.head?, K.clear k = true := by
    intro ht k hkv
    rw [ht] at hk
    cases vs with
    | nil => cases hkv
    | cons v vs => cases hkv; exact hk
  cases a <;> first
    | (cases ha; done)
    | exact Acts.append h hF (E := E) hR vs cx
    | exact Acts.createAccessorProperty h hF (E := E) hR vs cx (key rfl)
    | exact Acts.createDataProperty h hF (E := E) hR vs cx (key rfl)
    | exact Acts.createMutable h hF (E := E) hR vs cx
    | exact Acts.initializeContext h hF (E := E) hR vs cx
    | exact Acts.insertAt h hF (E := E) hR vs cx
    | exact Acts.pushContext h hF (E := E) hR vs cx
    | exact Acts.recordInitialized h hF (E := E) hR vs cx
    | exact Acts.removeContext h hF (E := E) hR vs cx
    | exact Acts.restoreContext h hF (E := E) hR vs cx
    | exact Acts.setAttributes h hF (E := E) hR vs cx (key rfl)
    | exact Acts.setBoundValue h hF (E := E) hR vs cx
    | exact Acts.setComponent h hF (E := E) hR vs cx
    | exact Acts.setInternalMethod h hF (E := E) hR vs cx
    | exact Acts.setOrdinaryMethods h hF (E := E) hR vs cx
    | exact Acts.setResumption h hF (E := E) hR vs cx
    | exact Acts.suspend h hF (E := E) hR vs cx

end Facts
