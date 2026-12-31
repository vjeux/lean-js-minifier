import Minify.Unknown.Values

/-!
# Primitives of arithmetic, with unknowns

Those that compute with a function of their own beside the cases on their arguments (spec 020 FR8).
-/

namespace Minify

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem real?_eq {v : Value M} (hv : F.isUnknown v = false) : Prim.real? (F.val v) = Prim.real? v := by
  cases v with
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

theorem realArith_alike (hR : R σ τ) (f : RealTerm → RealTerm → RealTerm) {args : List (Value M)} (hk : Known F args) :
    Alike F R F.val (Prim.realArith f args σ) (Prim.realArith f (args.map F.val) τ) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · exact .fail hR
  · exact .fail hR
  · simp only [List.map_cons, List.map_nil, Prim.realArith, real?_eq hk.head, real?_eq hk.tail.head]
    split
    · exact .ok hR
    · exact .fail hR
  · exact .fail hR

theorem fold_eq (f : Math → Math → Math) : ∀ (a : Math) {vs : List (Value M)}, Known F vs → Prim.fold f a (vs.map F.val) = Prim.fold f a vs
  | _, [], _ => rfl
  | a, v :: vs, hk => by
    cases v with
    | math b => exact fold_eq f (f a b) hk.tail
    | sym r => rw [List.map_cons, F.val_known hk.head]; rfl
    | _ => rfl

theorem roundDecimal_alike (hR : R σ τ) (up : Nat) (q : Rat) (e : Int) :
    Alike F R F.val (Prim.roundDecimal up q e σ : Res M (Value M)) (Prim.roundDecimal up q e τ) := by
  unfold Prim.roundDecimal
  split
  · exact ok_same hR (val_scaledTen ..)
  · exact .fail hR

/-- One case of a primitive: a value that is known, and then what the case computes. -/
macro "arith_case" hR:ident hk:ident : tactic => `(tactic| first
  | exact .fail $hR
  | exact .ok $hR
  | exact ok_same $hR (val_scaledTen ..)
  | exact defined_alike $hR _
  | exact bigOf_alike $hR _
  | exact withRoom_alike $hR _ _ _ _ (bigOf_alike $hR _)
  | exact withRoom_alike $hR _ _ _ _ (bigPow_alike $hR _ _)
  | exact roundDecimal_alike $hR _ _ _
  | exact realArith_alike $hR _ $hk)

namespace Prims

theorem min : Follows (M := M) Prim.min := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, vs⟩
  · exact .fail hR
  · cases v with
    | math a =>
      show Alike F R F.val (Prim.defined (Prim.fold Math.min a vs) σ) (Prim.defined (Prim.fold Math.min a (vs.map F.val)) τ)
      rw [fold_eq _ _ hk.tail]
      exact defined_alike hR _
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail hR
    | _ => exact .fail hR

theorem max : Follows (M := M) Prim.max := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, vs⟩
  · exact .fail hR
  · cases v with
    | math a =>
      show Alike F R F.val (Prim.defined (Prim.fold Math.max a vs) σ) (Prim.defined (Prim.fold Math.max a (vs.map F.val)) τ)
      rw [fold_eq _ _ hk.tail]
      exact defined_alike hR _
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail hR
    | _ => exact .fail hR

theorem roundDownDigits : Follows (M := M) Prim.roundDownDigits := by
  intro F R h E σ τ hR args hk
  peel 4
  all_goals first
    | arith_case hR hk
    | (rw [List.map_cons, F.val_known hk.head]; exact .fail hR)

theorem roundUpDigits : Follows (M := M) Prim.roundUpDigits := by
  intro F R h E σ τ hR args hk
  peel 4
  all_goals first
    | arith_case hR hk
    | (rw [List.map_cons, F.val_known hk.head]; exact .fail hR)

theorem toBigInt : Follows (M := M) Prim.toBigInt := by
  intro F R h E σ τ hR args hk
  peel 4
  all_goals first
    | arith_case hR hk
    | (rw [List.map_cons, F.val_known hk.head]; exact .fail hR)

end Prims

end Minify
