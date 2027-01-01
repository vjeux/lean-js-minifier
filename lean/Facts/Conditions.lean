import Facts.Types

/-!
# Conditions

What a condition of the machine is made of: comparisons, and the predicates of the text (`Ecma.Notation.Pred`). `Knowledge.asks` answers a predicate as the machine does,
when no argument is unknown and it has a proof here; otherwise it refuses (spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- What somebody who runs with unknowns says when nothing is known. -/
def orRefuse {α : Type} : Option α → Except Fault α
  | some a => .ok a
  | none => .error unknownFault

theorem orRefuse_ok {α : Type} {o : Option α} {a : α} (h : orRefuse o = .ok a) : o = some a := by cases o <;> cases h; rfl

theorem isPresent_eq (hF : F.Knows K) (v : Value M) : isPresent (F.val v) = isPresent v := by by_value v hF

/-! ## Comparisons -/

/-- An order that was found is the order of the values, since no unknown has one. -/
theorem compareValues_sound (hF : F.Knows K) {op : Compare} {v w : Value M} {b : Bool} (hb : compareValues op v w = .ok b) :
    compareValues op (F.val v) (F.val w) = .ok b := by
  cases v with
  | math a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | real a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | _ => cases w <;> first | exact hb | (cases hb; done)

/-- The same, where a Number beside a mathematical value counts by its value. -/
theorem compareByValue_sound {op : Compare} {v w : Value M} {b : Bool} (hb : compareByValue op v w = .ok b) :
    compareByValue op (F.val v) (F.val w) = .ok b := by
  cases v with
  | math a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | real a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | _ => cases w <;> first | exact hb | (cases hb; done)

/-! ## Questions about bindings, properties and fields -/

theorem bindingIs_sound (h : Fills M F R) (hR : R σ τ) {f : Binding M.toSorts → Bool} (hf : ∀ b, f (F.binding b) = f b) {vs : List (Value M)} {b : Bool}
    (hb : bindingIs f vs σ = .ok b) : bindingIs f (vs.map F.val) τ = .ok b := by
  have at_ (env : Ref) (n : M.Str) (hb : (match M.binding σ env n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding") : Except Fault Bool) = .ok b) :
      (match M.binding τ (F.addr env) n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding") : Except Fault Bool) = .ok b := by
    rw [h.binding env n hR]
    revert hb
    cases M.binding σ env n with
    | none => exact id
    | some c => intro hb; exact (congrArg Except.ok (hf c)).trans hb
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · cases hb
  · cases v <;> cases hb
  · cases v <;> first
      | (cases hb; done)
      | (cases w <;> first
          | (cases hb; done)
          | exact at_ _ _ hb)
  · cases v <;> first
      | (cases hb; done)
      | (cases w <;> cases hb)

theorem propertyIs_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {f : Property M.toSorts → Bool} (hf : ∀ p, f (F.property p) = f p) {vs : List (Value M)}
    (hc : K.clears vs = true) {b : Bool} (hb : propertyIs f vs σ = .ok b) : propertyIs f (vs.map F.val) τ = .ok b := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · cases hb
  · cases v with
    | prop o k =>
      show (match Prim.propertyOf τ (F.addr o) (F.val k) with | some p => .ok (f p) | none => .error (.stuck n%"no such property") : Except Fault Bool) = _
      rw [propertyOf_eq h hF hR o (show K.clear k = true from (K.clears_cons hc).1)]
      revert hb
      show (match Prim.propertyOf σ o k with | some p => .ok (f p) | none => .error (.stuck n%"no such property") : Except Fault Bool) = _ → _
      cases Prim.propertyOf σ o k with
      | none => exact id
      | some p => intro hb; exact (congrArg Except.ok (hf p)).trans hb
    | _ => cases hb
  · cases v <;> cases hb

theorem allFieldsOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : Prim.allFieldsOf τ (F.addr r) = (Prim.allFieldsOf σ r).map F.fields := by
  unfold Prim.allFieldsOf
  rw [h.field r _ hR, h.fields r hR]
  generalize M.field σ r Prim.askedBy = v
  by_value v hF

theorem hasField_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) (f : Name) : Prim.hasField τ (F.addr r) f = Prim.hasField σ r f := by
  unfold Prim.hasField
  rw [h.field r f hR, h.field r Prim.askedBy hR]
  generalize M.field σ r f = v
  cases v <;> first
    | rfl
    | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)
    | skip
  generalize M.field σ r Prim.askedBy = w
  by_value w hF

theorem isFullyPopulated_eq (h : Fills M F R) (hR : R σ τ) (d : Ref) : isFullyPopulated τ (F.addr d) = isFullyPopulated σ d := by
  simp only [isFullyPopulated, h.field d _ hR, isThere_eq]

/-! ## The predicates of the text -/

/-- The predicates with a proof. -/
def asked : Pred → Bool
  | .hasAtMostDigits | .hasBinding | .hasDuplicates | .hasNoFields | .hasOwnProperty | .hostSupports | .isAccessorProperty | .isDataProperty | .isFinite
  | .isFullyPopulated | .isStrictModeCode | .isSuspended | .isUninitialized | .isEmpty | .isMutable | .isStrictBinding | .isIndirect | .isDeletable
  | .hostIsBrowser | .implementationDecides | .isReached | .has | .productionMatches | .contextStackEmpty => true
  | _ => false

/-- Whether no unknown is in what a predicate looks at in the store. -/
def Knowledge.clearBehind (K : Knowledge M.toSorts) (σ : M.Store) : Pred → List (Value M) → Bool
  | .hasDuplicates, .list r :: _ => K.clears (M.elems σ r)
  | _, _ => true

/-- What a predicate says, when that is so whatever the unknowns are. -/
def Knowledge.asks (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (p : Pred) (vs : List (Value M)) : Except Fault Bool :=
  match asked p && K.clears vs && K.clearBehind σ p vs with
  | true => predicate E σ p vs
  | false => .error unknownFault

theorem anySame_eq (hF : F.Knows K) (b : Bool) {v : Value M} (hv : K.clear v = true) : ∀ {vs : List (Value M)}, K.clears vs = true →
    (vs.map F.val).any (sameIn b (F.val v)) = vs.any (sameIn b v)
  | [], _ => rfl
  | w :: ws, h => by
    have h := K.clears_cons h
    simp only [List.map_cons, List.any_cons, sameIn_eq hF b v w hv h.1, anySame_eq hF b hv h.2]

theorem hasDuplicatesByValue_eq (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true →
    hasDuplicates isSameByValue (vs.map F.val) = hasDuplicates isSameByValue vs
  | [], _ => rfl
  | v :: vs, h => by
    have h := K.clears_cons h
    have this : (vs.map F.val).any (isSameByValue (F.val v)) = vs.any (isSameByValue v) := anySame_eq hF true h.1 h.2
    simp only [List.map_cons, hasDuplicates, hasDuplicatesByValue_eq hF h.2, this]

/-- By the arguments of a predicate: where it has an answer, they are no unknowns. -/
macro "by_answer" vs:ident hb:ident : tactic => `(tactic| (
  rcases $vs:ident with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | (cases $hb:ident; done)
    | exact $hb
    | (cases v <;> first
        | (cases $hb:ident; done)
        | exact $hb
        | (cases w <;> first
            | (cases $hb:ident; done)
            | exact $hb))))

namespace Preds

theorem hasAtMostDigits (vs : List (Value M)) {b : Bool} (hb : predicate E σ .hasAtMostDigits vs = .ok b) : predicate (F.env E) τ .hasAtMostDigits (vs.map F.val) = .ok b := by
  have wrong (v w : Value M) (ws : List (Value M)) (hw : ∀ n, w = .math (.int (.ofNat n)) → ws ≠ []) : predicate E σ .hasAtMostDigits (v :: w :: ws) = badTest := by
    cases w with
    | math c => cases c with
      | int n => cases n with
        | ofNat n => cases ws with
          | nil => exact absurd rfl (hw n rfl)
          | cons x xs => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
        | negSucc n => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
      | _ => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
    | _ => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · cases hb
  · cases v <;> first | (cases hb; done) | (rename_i a; cases a <;> cases hb)
  · by_cases hw : ∃ n, w = .math (.int (.ofNat n)) ∧ ws = []
    · obtain ⟨n, rfl, rfl⟩ := hw
      cases v <;> first | (cases hb; done) | exact hb | (rename_i a; cases a <;> first | exact hb | (cases hb; done))
    · rw [wrong v w ws fun n hn he => hw ⟨n, hn, he⟩] at hb
      cases hb

variable (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {vs : List (Value M)} {b : Bool}
include h hR

theorem hasBinding (hb : predicate E σ .hasBinding vs = .ok b) : predicate (F.env E) τ .hasBinding (vs.map F.val) = .ok b := by
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | (cases hb; done)
    | (cases v <;> cases hb; done)
    | (cases v <;> cases w <;> first
        | (cases hb; done)
        | (rename_i env n
           refine Eq.trans (congrArg Except.ok ?_) hb
           show (M.binding τ (F.addr env) n).isSome = (M.binding σ env n).isSome
           rw [h.binding env n hR]; cases M.binding σ env n <;> rfl))

theorem isFullyPopulated (hb : predicate E σ .isFullyPopulated vs = .ok b) : predicate (F.env E) τ .isFullyPopulated (vs.map F.val) = .ok b := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · cases hb
  · cases v with
    | record d => exact (congrArg Except.ok (isFullyPopulated_eq h hR d)).trans hb
    | _ => cases hb
  · cases v <;> cases hb

theorem isEmpty (hb : predicate E σ .isEmpty vs = .ok b) : predicate (F.env E) τ .isEmpty (vs.map F.val) = .ok b := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · cases hb
  · cases v with
    | list r => exact (congrArg (fun n => Except.ok (Nat.beq n 0)) (h.length r hR)).trans hb
    | text s => exact hb
    | str s => exact hb
    | _ => cases hb
  · cases v <;> cases hb

include hF

theorem hasDuplicates (hc : K.clearBehind σ .hasDuplicates vs = true) (hb : predicate E σ .hasDuplicates vs = .ok b) :
    predicate (F.env E) τ .hasDuplicates (vs.map F.val) = .ok b := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · cases hb
  · cases v with
    | list r =>
      refine Eq.trans ?_ hb
      show Except.ok (Machine.hasDuplicates isSame (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSame (M.elems σ r))
      rw [h.elems r hR, hasDuplicates_eq hF hc]
    | _ => cases hb
  · cases v with
    | list r =>
      refine Eq.trans ?_ hb
      show Except.ok (Machine.hasDuplicates isSameByValue (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSameByValue (M.elems σ r))
      rw [h.elems r hR, hasDuplicatesByValue_eq hF hc]
    | _ => cases hb

theorem hasNoFields (hb : predicate E σ .hasNoFields vs = .ok b) : predicate (F.env E) τ .hasNoFields (vs.map F.val) = .ok b := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · cases hb
  · cases v with
    | record d =>
      refine Eq.trans ?_ hb
      show (Prim.allFieldsOf τ (F.addr d)).map (·.isEmpty) = (Prim.allFieldsOf σ d).map (·.isEmpty)
      rw [allFieldsOf_eq h hF hR]
      cases Prim.allFieldsOf σ d with
      | error e => rfl
      | ok fs => cases fs <;> rfl
    | _ => cases hb
  · cases v <;> cases hb

theorem hasOwnProperty (hc : K.clears vs = true) (hb : predicate E σ .hasOwnProperty vs = .ok b) : predicate (F.env E) τ .hasOwnProperty (vs.map F.val) = .ok b := by
  rcases vs with _ | ⟨v, _ | ⟨k, _ | ⟨x, xs⟩⟩⟩
  · cases hb
  · cases v <;> cases hb
  · cases v with
    | obj o =>
      refine Eq.trans ?_ hb
      show (match (F.val k).key? with | some k => .ok (M.prop τ (F.addr o) k).isSome | none => badTest : Except Fault Bool) =
        match k.key? with | some k => .ok (M.prop σ o k).isSome | none => badTest
      rw [hF.key? (K.clears_cons (K.clears_cons hc).2).1]
      cases k.key? with
      | none => rfl
      | some k =>
        show Except.ok (M.prop τ (F.addr o) (F.key k)).isSome = Except.ok (M.prop σ o k).isSome
        rw [h.prop o k hR]; cases M.prop σ o k <;> rfl
    | _ => cases hb
  · cases v <;> cases hb

end Preds

/-- spec 025 FR2: what is said of a predicate is so, whatever the unknowns are and wherever the cells are. -/
theorem Knowledge.asks_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {p : Pred} {vs : List (Value M)} {b : Bool} (hb : K.asks E σ p vs = .ok b) :
    predicate (F.env E) τ p (vs.map F.val) = .ok b := by
  unfold Knowledge.asks at hb
  split at hb
  case h_2 => cases hb
  next ha =>
  simp only [Bool.and_eq_true] at ha
  obtain ⟨⟨hp, hc⟩, hs⟩ := ha
  cases p <;> first
    | (cases hp; done)
    | exact hb
    | exact Preds.hasAtMostDigits vs hb
    | exact Preds.hasBinding h hR hb
    | exact Preds.hasDuplicates h hF hR hs hb
    | exact Preds.hasNoFields h hF hR hb
    | exact Preds.hasOwnProperty h hF hR hc hb
    | exact Preds.isFullyPopulated h hR hb
    | exact Preds.isEmpty h hR hb
    | exact propertyIs_sound h hF hR (fun p => by cases p <;> rfl) hc hb
    | exact bindingIs_sound h hR (fun b => by cases b <;> rfl) hb
    | (by_answer vs hb; done)
    | (obtain ⟨P, callers, cx, ag⟩ := E
       cases cx <;> cases vs <;> first | exact hb | (cases hb; done))

end Facts
