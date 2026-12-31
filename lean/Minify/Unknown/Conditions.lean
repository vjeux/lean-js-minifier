import Minify.Unknown.Types

/-!
# Conditions, under other addresses

The predicates that a click asks (`Ecma.Notation.Pred`), comparisons, and what else a condition of the machine is made of (spec 020 FR2).
-/

namespace Minify

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- A condition of values says with other addresses what it said. -/
def SameAnswer (f g : List (Value M) → Except Fault Bool) (F : Filling M.toSorts) : Prop := ∀ vs, g (vs.map F.val) = f vs

theorem isPresent_eq (hF : F.Pure) (v : Value M) : isPresent (F.val v) = isPresent v := by by_value v hF

/-! ## Comparisons -/

theorem compareValues_eq (hF : F.Pure) (op : Compare) (v w : Value M) : compareValues op (F.val v) (F.val w) = compareValues op v w := by
  cases v with
  | sym r =>
    rw [hF.sym]
    cases w <;> first
      | rfl
      | (rw [hF.sym] <;> rfl)
  | math a => cases a <;> cases w <;> first
    | rfl
    | (rw [hF.sym] <;> rfl)
  | real a => cases a <;> cases w <;> first
    | rfl
    | (rw [hF.sym] <;> rfl)
  | _ => cases w <;> first
    | rfl
    | (rw [hF.sym] <;> rfl)

/-! ## Questions about bindings, properties and fields -/

theorem bindingIs_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) {f : Binding M.toSorts → Bool} (hf : ∀ b, f (F.binding b) = f b) (vs : List (Value M)) :
    bindingIs f (vs.map F.val) τ = bindingIs f vs σ := by
  have at_ (env : Ref) (n : M.Str) : (match M.binding τ (F.addr env) n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding") : Except Fault Bool) =
      match M.binding σ env n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding") := by
    rw [h.binding env n hR]
    cases M.binding σ env n with
    | none => rfl
    | some b => exact congrArg Except.ok (hf b)
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
  · cases v <;> first
      | (cases w <;> first
          | rfl
          | exact at_ _ _
          | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl))
      | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
  · cases v <;> cases w <;> first
      | rfl
      | (simp only [List.map_cons, hF.sym] <;> rfl)

theorem propertyIs_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) {f : Property M.toSorts → Bool} (hf : ∀ p, f (F.property p) = f p) (vs : List (Value M)) :
    propertyIs f (vs.map F.val) τ = propertyIs f vs σ := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · cases v with
    | prop o k =>
      show (match Prim.propertyOf τ (F.addr o) (F.val k) with | some p => .ok (f p) | none => .error (.stuck n%"no such property") : Except Fault Bool) =
        match Prim.propertyOf σ o k with | some p => .ok (f p) | none => .error (.stuck n%"no such property")
      rw [propertyOf_eq h hF hR]
      cases Prim.propertyOf σ o k with
      | none => rfl
      | some p => exact congrArg Except.ok (hf p)
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym]; rfl
    | _ => rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, hF.sym] <;> rfl)

theorem allFieldsOf_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (r : Ref) : Prim.allFieldsOf τ (F.addr r) = (Prim.allFieldsOf σ r).map F.fields := by
  unfold Prim.allFieldsOf
  rw [h.field r _ hR, h.fields r hR]
  generalize M.field σ r Prim.askedBy = v
  by_value v hF

theorem hasField_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (r : Ref) (f : Name) : Prim.hasField τ (F.addr r) f = Prim.hasField σ r f := by
  unfold Prim.hasField
  rw [h.field r f hR, h.field r Prim.askedBy hR]
  generalize M.field σ r f = v
  cases v <;> first
    | rfl
    | (rw [hF.sym] <;> rfl)
    | skip
  generalize M.field σ r Prim.askedBy = w
  by_value w hF

theorem isFullyPopulated_eq (h : Fills M F R) (hR : R σ τ) (d : Ref) : isFullyPopulated τ (F.addr d) = isFullyPopulated σ d := by
  simp only [isFullyPopulated, h.field d _ hR, isThere_eq]

/-! ## The predicates that a click asks -/

/-- The predicates with a proof. The others are refused. -/
def asked : Pred → Bool
  | .hasAtMostDigits | .hasBinding | .hasDuplicates | .hasNoFields | .hasOwnProperty | .hostSupports | .isAccessorProperty | .isDataProperty | .isFinite
  | .isFullyPopulated | .isStrictModeCode | .isSuspended | .isUninitialized | .isEmpty | .isMutable | .isStrictBinding | .isIndirect | .isDeletable
  | .hostIsBrowser | .implementationDecides | .isReached | .has | .productionMatches | .contextStackEmpty => true
  | _ => false

/-- By the arguments of a predicate: how many there are, and what kind each is. -/
macro "by_args" vs:ident hF:ident : tactic => `(tactic| (
  rcases $vs:ident with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | rfl
    | (cases v <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, Filling.Pure.sym $hF] <;> rfl)
        | (cases w <;> first
            | rfl
            | (simp only [List.map_cons, List.map_nil, Filling.Pure.sym $hF] <;> rfl)))))

theorem hasDuplicatesByValue_eq (hF : F.Pure) : ∀ vs : List (Value M),
    hasDuplicates isSameByValue (vs.map F.val) = hasDuplicates isSameByValue vs
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, hasDuplicates, List.any_map, hasDuplicatesByValue_eq hF vs]
    rw [show (isSameByValue (F.val v) ∘ F.val) = isSameByValue v from funext fun w => isSameByValue_eq hF v w]

namespace Preds

variable (h : Fills M F R) (hF : F.Pure) (hR : R σ τ)
include h hF hR

omit h hR in
theorem isFinite (vs : List (Value M)) : predicate (F.env E) τ .isFinite (vs.map F.val) = predicate E σ .isFinite vs := by by_args vs hF

omit h hR in
theorem hasAtMostDigits (vs : List (Value M)) : predicate (F.env E) τ .hasAtMostDigits (vs.map F.val) = predicate E σ .hasAtMostDigits vs := by
  have other (v w : Value M) (ws : List (Value M)) (hv : ∀ x, v ≠ .math x) (hv' : ∀ q e, v ≠ .real (.decimal q e)) (E : Env M) (σ : M.Store) :
      predicate E σ .hasAtMostDigits (v :: w :: ws) = badTest := by
    cases v <;> first
      | rfl
      | exact absurd rfl (hv _)
      | (rename_i a; cases a <;> first | rfl | exact absurd rfl (hv' _ _))
  have wrong (v w : Value M) (ws : List (Value M)) (hw : ∀ n, w = .math (.int (.ofNat n)) → ws ≠ []) (E : Env M) (σ : M.Store) :
      predicate E σ .hasAtMostDigits (v :: w :: ws) = badTest := by
    by_cases hv : (∀ x, v ≠ .math x) ∧ ∀ q e, v ≠ .real (.decimal q e)
    · exact other v w ws hv.1 hv.2 E σ
    · cases w with
      | math b => cases b with
        | int n => cases n with
          | ofNat n => cases ws with
            | nil => exact absurd rfl (hw n rfl)
            | cons x xs => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
          | negSucc n => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
        | _ => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
      | _ => cases v <;> first | rfl | (rename_i a; cases a <;> rfl)
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl) | (rename_i a; cases a <;> rfl)
  · by_cases hw : ∃ n, w = .math (.int (.ofNat n)) ∧ ws = []
    · obtain ⟨n, rfl, rfl⟩ := hw
      cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl) | (rename_i a; cases a <;> rfl)
    · rw [wrong v w ws (fun n hn he => hw ⟨n, hn, he⟩)]
      refine wrong (F.val v) (F.val w) (ws.map F.val) (fun n hn he => hw ⟨n, ?_, List.map_eq_nil_iff.1 he⟩) (F.env E) τ
      cases w <;> first
        | exact hn
        | (cases hn; done)
        | (rw [hF.sym] at hn; cases hn)

theorem hasBinding (vs : List (Value M)) : predicate (F.env E) τ .hasBinding (vs.map F.val) = predicate E σ .hasBinding vs := by
  have at_ (env : Ref) (n : M.Str) : (M.binding τ (F.addr env) n).isSome = (M.binding σ env n).isSome := by
    rw [h.binding env n hR]; cases M.binding σ env n <;> rfl
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | rfl
    | (cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl))
    | (cases v <;> cases w <;> first
        | rfl
        | exact congrArg Except.ok (at_ _ _)
        | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl))

theorem hasDuplicates (vs : List (Value M)) : predicate (F.env E) τ .hasDuplicates (vs.map F.val) = predicate E σ .hasDuplicates vs := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · cases v with
    | list r =>
      show Except.ok (Machine.hasDuplicates isSame (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSame (M.elems σ r))
      rw [h.elems r hR, hasDuplicates_eq hF]
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl
    | _ => rfl
  · cases v with
    | list r =>
      show Except.ok (Machine.hasDuplicates isSameByValue (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSameByValue (M.elems σ r))
      rw [h.elems r hR, hasDuplicatesByValue_eq hF]
    | sym r => simp only [List.map_cons, hF.sym] <;> rfl
    | _ => rfl

theorem hasNoFields (vs : List (Value M)) : predicate (F.env E) τ .hasNoFields (vs.map F.val) = predicate E σ .hasNoFields vs := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · cases v with
    | record d =>
      show (Prim.allFieldsOf τ (F.addr d)).map (·.isEmpty) = (Prim.allFieldsOf σ d).map (·.isEmpty)
      rw [allFieldsOf_eq h hF hR]
      cases Prim.allFieldsOf σ d with
      | error e => rfl
      | ok fs => cases fs <;> rfl
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl
    | _ => rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, hF.sym] <;> rfl)

theorem hasOwnProperty (vs : List (Value M)) : predicate (F.env E) τ .hasOwnProperty (vs.map F.val) = predicate E σ .hasOwnProperty vs := by
  rcases vs with _ | ⟨v, _ | ⟨k, _ | ⟨x, xs⟩⟩⟩
  · rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
  · cases v with
    | obj o =>
      show (match (F.val k).key? with | some k => .ok (M.prop τ (F.addr o) k).isSome | none => badTest : Except Fault Bool) =
        match k.key? with | some k => .ok (M.prop σ o k).isSome | none => badTest
      rw [hF.key?]
      cases k.key? with
      | none => rfl
      | some k =>
        show Except.ok (M.prop τ (F.addr o) (F.key k)).isSome = Except.ok (M.prop σ o k).isSome
        rw [h.prop o k hR]; cases M.prop σ o k <;> rfl
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl
    | _ => rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, hF.sym] <;> rfl)

theorem isFullyPopulated (vs : List (Value M)) : predicate (F.env E) τ .isFullyPopulated (vs.map F.val) = predicate E σ .isFullyPopulated vs := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · cases v with
    | record d => exact congrArg Except.ok (isFullyPopulated_eq h hR d)
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl
    | _ => rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, hF.sym] <;> rfl)

theorem isEmpty (vs : List (Value M)) : predicate (F.env E) τ .isEmpty (vs.map F.val) = predicate E σ .isEmpty vs := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · cases v with
    | list r => exact congrArg (fun n => Except.ok (Nat.beq n 0)) (h.length r hR)
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl
    | _ => rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, hF.sym] <;> rfl)

end Preds

theorem predicate_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (p : Pred) (hp : asked p = true) (vs : List (Value M)) :
    predicate (F.env E) τ p (vs.map F.val) = predicate E σ p vs := by
  cases p <;> first
    | (cases hp; done)
    | rfl
    | exact Preds.isFinite hF vs
    | exact Preds.hasAtMostDigits hF vs
    | exact Preds.hasBinding h hF hR vs
    | exact Preds.hasDuplicates h hF hR vs
    | exact Preds.hasNoFields h hF hR vs
    | exact Preds.hasOwnProperty h hF hR vs
    | exact Preds.isFullyPopulated h hF hR vs
    | exact Preds.isEmpty h hF hR vs
    | exact propertyIs_eq h hF hR (fun p => by cases p <;> rfl) vs
    | exact bindingIs_eq h hF hR (fun b => by cases b <;> rfl) vs
    | (by_args vs hF; done)
    | (obtain ⟨P, callers, cx, ag⟩ := E
       cases cx <;> cases vs <;> rfl)

end Minify
