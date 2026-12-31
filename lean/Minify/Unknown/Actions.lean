import Minify.Unknown.Frames

/-!
# Actions, under other addresses

The step primitives that a click goes through (spec 020 FR2). `acts` lists them, and the others are refused.
-/

namespace Minify

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- An action does with other addresses what it did. -/
def ActsAlike (f : Env M → List (Value M) → M.Store → List Ref → Acted M) : Prop :=
  ∀ {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Pure) {E : Env M} {σ τ : M.Store} (_ : R σ τ) (vs : List (Value M))
    (cx : List Ref), AlikeA F R (f E vs σ cx) (f (F.env E) (vs.map F.val) τ (cx.map F.addr))

theorem flag_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (d : Ref) (f : Name) : Act.flag τ (F.addr d) f = Act.flag σ d f := by
  unfold Act.flag
  rw [h.field d f hR]
  generalize M.field σ d f = v
  by_value v hF

theorem fieldOr_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (d : Ref) (f : Name) (w : LanguageValue M.toSorts) :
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
    | (rw [hF.sym] at hl ⊢; exact hl)

/-- What an attribute says when it is a Boolean, and otherwise what it was. -/
def orBool (v : Value M) (b : Bool) : Bool :=
  match v with
  | .bool b => b
  | _ => b

theorem orBool_eq (hF : F.Pure) (v : Value M) (b : Bool) : orBool (F.val v) b = orBool v b := by by_value v hF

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

theorem written_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (d : Ref) (p : Property M.toSorts) :
    Act.written τ (F.addr d) (F.property p) = (Act.written σ d p).map F.property := by
  cases p with
  | data v w e c =>
    simp only [Filling.property, written_data, fieldOr_eq h hF hR, h.field d _ hR, orBool_eq hF, F.isAbsent_val]
    cases (M.field σ d n%"Get").isAbsent && (M.field σ d n%"Set").isAbsent <;> cases Act.fieldOr σ d n%"Value" v <;> rfl
  | accessor g s e c =>
    simp only [Filling.property, written_accessor, fieldOr_eq h hF hR, h.field d _ hR, orBool_eq hF, F.isAbsent_val]
    cases (M.field σ d n%"Value").isAbsent && (M.field σ d n%"Writable").isAbsent <;> cases Act.fieldOr σ d n%"Get" g <;>
      cases Act.fieldOr σ d n%"Set" s <;> rfl

theorem forgetDepth_alike (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (cx : List Ref) : R (Act.forgetDepth σ cx) (Act.forgetDepth τ (cx.map F.addr)) := by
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
macro "act_other" hF:ident hR:ident : tactic => `(tactic| first
  | exact .fail $hR
  | exact .ok $hR
  | (simp only [List.map_cons, List.map_nil, Filling.Pure.sym $hF]; first | exact .fail $hR | exact .ok $hR))

theorem one {f : Env M → List (Value M) → M.Store → List Ref → Acted M} (hf : ∀ E vs σ cx, f E vs σ cx = match vs with | [.record _] => .ok σ cx | _ => Act.badArgs σ) :
    ActsAlike f := by
  intro F R h hF E σ τ hR vs cx
  rw [hf, hf]
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v <;> act_other hF hR

theorem initializeContext : ActsAlike (M := M) Act.initializeContext := one fun _ vs _ _ => by rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> first | rfl | (cases v <;> rfl)
theorem suspend : ActsAlike (M := M) Act.suspend := one fun _ vs _ _ => by rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> first | rfl | (cases v <;> rfl)

theorem setOrdinaryMethods : ActsAlike (M := M) Act.setOrdinaryMethods := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v <;> act_other hF hR

theorem pushContext : ActsAlike (M := M) Act.pushContext := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail hR
  · cases v with
    | record c =>
      simp only [List.map_cons, List.map_nil, Filling.val, Act.pushContext, depth?_eq h hF hR]
      cases Act.depth? σ cx with
      | none => exact AlikeA.ok (cx := c :: cx) hR
      | some n => exact AlikeA.ok (cx := c :: cx) (h.setField c _ (.math (.int (.ofNat (n + 1)))) hR)
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> act_other hF hR

theorem removeContext : ActsAlike (M := M) Act.removeContext := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail hR
  · cases v with
    | record a =>
      cases cx with
      | nil => exact .fail hR
      | cons c cx =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.removeContext, F.beq_addr]
        cases Nat.beq a c with
        | true => exact .ok (forgetDepth_alike h hF hR (c :: cx))
        | false => exact .fail hR
    | sym r => cases cx <;> act_other hF hR
    | _ => cases cx <;> exact .fail hR
  · cases v <;> cases cx <;> act_other hF hR

theorem restoreContext : ActsAlike (M := M) Act.restoreContext := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v with
    | record a => cases w with
      | record b =>
        rcases cx with _ | ⟨c, _ | ⟨d, cx⟩⟩
        · exact .fail hR
        · exact .fail hR
        · simp only [List.map_cons, List.map_nil, Filling.val, Act.restoreContext, F.beq_addr]
          cases Nat.beq a c && Nat.beq b d with
          | true => exact AlikeA.ok (cx := d :: cx) (forgetDepth_alike h hF hR (c :: d :: cx))
          | false => exact .fail hR
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> act_other hF hR

theorem setComponent : ActsAlike (M := M) Act.setComponent := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v <;> cases w <;> act_other hF hR
  · cases v with
    | record c => cases w with
      | enum f => exact .ok (h.setField c f x hR)
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> act_other hF hR

theorem setInternalMethod : ActsAlike (M := M) Act.setInternalMethod := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v <;> cases w <;> act_other hF hR
  · cases v with
    | obj o => cases w with
      | enum m => cases x with
        | alg a => exact .ok (h.setField o m (.alg a) hR)
        | sym r => act_other hF hR
        | _ => exact .fail hR
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> cases x <;> act_other hF hR

theorem createMutable : ActsAlike (M := M) Act.createMutable := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v <;> cases w <;> act_other hF hR
  · cases v with
    | record env => cases w with
      | str n => cases x with
        | bool b => exact .ok (h.setBinding env n (.uninitialized true false b) hR)
        | sym r => act_other hF hR
        | _ => exact .fail hR
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> cases x <;> act_other hF hR

theorem recordInitialized : ActsAlike (M := M) Act.recordInitialized := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v with
    | record env => cases w with
      | str n =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.recordInitialized, h.binding env n hR]
        cases M.binding σ env n with
        | none => exact .fail hR
        | some b => cases b <;> first | exact .fail hR | exact .ok hR
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> act_other hF hR

theorem setBoundValue : ActsAlike (M := M) Act.setBoundValue := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v <;> cases w <;> act_other hF hR
  · cases v with
    | record env => cases w with
      | str n =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.setBoundValue, h.binding env n hR, F.language?]
        cases x.language? with
        | none => cases M.binding σ env n with
          | none => exact .fail hR
          | some b => cases b <;> exact .fail hR
        | some x => cases M.binding σ env n with
          | none => exact .fail hR
          | some b => cases b with
            | direct u m s d => exact .ok (h.setBinding env n (.direct x m s d) hR)
            | uninitialized m s d => exact .ok (h.setBinding env n (.direct x m s d) hR)
            | indirect a b => exact .fail hR
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> act_other hF hR

theorem createDataProperty : ActsAlike (M := M) Act.createDataProperty := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨k, _ | ⟨v, _ | ⟨w, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail hR
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v with
    | obj o => cases w with
      | record d =>
        have hv := fieldOr_eq h hF hR d n%"Value" (.undefined)
        rw [show F.lang (.undefined : LanguageValue M.toSorts) = .undefined from rfl] at hv
        simp only [List.map_cons, List.map_nil, Filling.val, Act.createDataProperty, hF.key?, hv, flag_eq h hF hR]
        cases k.key? with
        | none => cases Act.fieldOr σ d n%"Value" .undefined <;> exact .fail hR
        | some k => cases Act.fieldOr σ d n%"Value" .undefined with
          | none => exact .fail hR
          | some x => exact .ok (h.setProp o k (.data x _ _ _) hR)
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> act_other hF hR

theorem setAttributes : ActsAlike (M := M) Act.setAttributes := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨k, _ | ⟨v, _ | ⟨w, _ | ⟨y, ys⟩⟩⟩⟩
  · exact .fail hR
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v with
    | obj o => cases w with
      | record d =>
        simp only [List.map_cons, List.map_nil, Filling.val, Act.setAttributes, hF.key?]
        cases k.key? with
        | none => exact .fail hR
        | some k =>
          simp only [Option.map_some, h.prop o k hR]
          cases M.prop σ o k with
          | none => exact .fail hR
          | some p =>
            simp only [Option.map_some, written_eq h hF hR]
            cases Act.written σ d p with
            | none => exact .fail hR
            | some q => exact .ok (h.setProp o k q hR)
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> act_other hF hR

theorem setResumption : ActsAlike (M := M) Act.setResumption := by
  intro F R h hF E σ τ hR vs cx
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail hR
  · cases v <;> act_other hF hR
  · cases v with
    | record c => cases w with
      | closure a cs =>
        simp only [List.map_cons, List.map_nil, Filling.val, F.vals_eq, Act.setResumption]
        show AlikeA F R _ (match E.prog.def? a with | some (.proc q) => _ | _ => _)
        cases E.prog.def? a with
        | none => exact .fail hR
        | some d => cases d with
          | host => exact .fail hR
          | proc q =>
            have hb := bindArgs_alike h false q.params cs hR
            simp only
            revert hb
            generalize bindArgs false q.params cs σ = x, bindArgs false q.params (cs.map F.val) τ = y
            intro hb
            cases hb with
            | fail hR => exact .fail hR
            | unknown => exact .unknown
            | @ok vs σ τ hR =>
              have := h.setSuspended c [.alg q.id 0 (initialLocals vs q.size) 0] hR
              simp only [Act.startOf, initialLocals_eq]
              exact .ok this
      | sym r => act_other hF hR
      | _ => exact .fail hR
    | sym r => act_other hF hR
    | _ => exact .fail hR
  · cases v <;> cases w <;> act_other hF hR

end Acts

/-- The actions with a proof. -/
def acts : Action → Bool
  | .createDataProperty | .createMutable | .initializeContext | .pushContext | .recordInitialized | .removeContext | .restoreContext | .setAttributes
  | .setBoundValue | .setComponent | .setInternalMethod | .setOrdinaryMethods | .setResumption | .suspend => true
  | _ => false

theorem act_alike {a : Action} (ha : acts a = true) : ActsAlike (M := M) (Act.run a) := by
  cases a <;> first
    | (cases ha; done)
    | exact Acts.createDataProperty
    | exact Acts.createMutable
    | exact Acts.initializeContext
    | exact Acts.pushContext
    | exact Acts.recordInitialized
    | exact Acts.removeContext
    | exact Acts.restoreContext
    | exact Acts.setAttributes
    | exact Acts.setBoundValue
    | exact Acts.setComponent
    | exact Acts.setInternalMethod
    | exact Acts.setOrdinaryMethods
    | exact Acts.setResumption
    | exact Acts.suspend

end Minify
