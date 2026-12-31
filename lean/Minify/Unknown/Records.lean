import Minify.Unknown.Arithmetic

/-!
# Lists, Records, objects and sums, with unknowns

Primitives that a click goes through and that `prim` doesn't prove by itself (spec 020 FR8).
-/

namespace Minify

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem allElems_eq (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)}, Known F vs →
    Prim.allElems τ (vs.map F.val) = (Prim.allElems σ vs).map (List.map F.val)
  | [], _ => rfl
  | v :: vs, hk => by
    have ih := allElems_eq h hR hk.tail
    cases v with
    | list r =>
      simp only [List.map_cons, Filling.val, Prim.allElems, ih, h.elems r hR]
      cases Prim.allElems σ vs with
      | none => rfl
      | some ws => simp only [Option.map_some, List.map_append]
    | sym r => rw [List.map_cons, F.val_known hk.head]; rfl
    | _ => rfl

theorem extended_alike (h : Fills M F R) (hR : R σ τ) (r : Ref) (vs : List (Value M)) :
    Alike F R F.val (Prim.extended r vs σ) (Prim.extended (F.addr r) (vs.map F.val) τ) := by
  have hr : (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 := h.alloc_ref n%"List" [] hR
  have hs := h.alloc n%"List" [] hR
  show Alike F R F.val (.ok (.list (M.alloc σ n%"List" []).1) (M.extend (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 r vs))
    (.ok (.list (M.alloc τ n%"List" []).1) (M.extend (M.alloc τ n%"List" []).2 (M.alloc τ n%"List" []).1 (F.addr r) (vs.map F.val)))
  rw [hr]
  exact .ok (h.extend _ r vs hs)

/-- The slots of a new object are named by the specification, so an unknown is none of the names. -/
theorem slots_eq : ∀ vs : List (Value M), Prim.slots (vs.map F.val) = (Prim.slots vs).map F.fields
  | [] => rfl
  | v :: vs => by
    have ih := slots_eq vs
    cases v with
    | enum f =>
      simp only [List.map_cons, Filling.val, Prim.slots, ih]
      cases Prim.slots vs <;> rfl
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [List.map_cons, e]
      cases w <;> first
        | (cases hw; done)
        | rfl
    | _ => rfl

namespace Prims

theorem listConcat : Follows (M := M) Prim.listConcat := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, vs⟩
  · exact newList_alike h hR []
  · cases v with
    | list r =>
      show Alike F R F.val (match Prim.allElems σ vs with | some ws => Prim.extended r ws σ | none => Prim.badArgs σ)
        (match Prim.allElems τ (vs.map F.val) with | some ws => Prim.extended (F.addr r) ws τ | none => Prim.badArgs τ)
      rw [allElems_eq h hR hk.tail]
      cases Prim.allElems σ vs with
      | none => exact .fail hR
      | some ws => exact extended_alike h hR r ws
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail hR
    | _ => exact .fail hR

theorem copy : Follows (M := M) Prim.copy := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail hR
  · cases v with
    | list r => exact extended_alike h hR r []
    | record r =>
      show Alike F R F.val
        (match M.kind σ r with | some k => (match M.alloc σ k (M.fields σ r) with | (r', σ) => .ok (.record r') σ) | none => Prim.badArgs σ)
        (match M.kind τ (F.addr r) with
          | some k => (match M.alloc τ k (M.fields τ (F.addr r)) with | (r', τ) => .ok (.record r') τ)
          | none => Prim.badArgs τ)
      rw [h.kind r hR, h.fields r hR]
      cases M.kind σ r with
      | none => exact .fail hR
      | some k => exact alloc_alike h hR k _ .record fun _ => rfl
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail hR
    | _ => exact .fail hR
  · cases v with
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail hR
    | _ => exact .fail hR

theorem newObject : Follows (M := M) Prim.newObject := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail hR
  · cases v with
    | list r =>
      show Alike F R F.val
        (match Prim.slots (M.elems σ r) with | some fs => (match M.alloc σ n%"Object" fs with | (o, σ) => .ok (.obj o) σ) | none => Prim.badArgs σ)
        (match Prim.slots (M.elems τ (F.addr r)) with
          | some fs => (match M.alloc τ n%"Object" fs with | (o, τ) => .ok (.obj o) τ)
          | none => Prim.badArgs τ)
      rw [h.elems r hR, slots_eq]
      cases Prim.slots (M.elems σ r) with
      | none => exact .fail hR
      | some fs => exact alloc_alike h hR _ fs .obj fun _ => rfl
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail hR
    | _ => exact .fail hR
  · cases v with
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .fail hR
    | _ => exact .fail hR

theorem currentRealm : Follows (M := M) Prim.currentRealm := by
  intro F R h E σ τ hR args hk
  obtain ⟨P, callers, cx, ag⟩ := E
  rcases args with _ | ⟨v, vs⟩
  · cases cx with
    | nil => exact .fail hR
    | cons c cs => exact fieldOf_alike h hR c _
  · cases cx <;> exact .fail hR

theorem add : Follows (M := M) Prim.add := by
  intro F R h E σ τ hR args hk
  have ha := realArith_alike (F := F) hR RealTerm.add hk
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals (try simp only [List.map_cons, List.map_nil, Filling.val, hk] at ha ⊢)
  all_goals first
    | exact ha
    | arith_case hR hk
    | (simp only [Prim.add]; split <;> first | exact addDecimal_alike hR _ _ _ | exact .fail hR)

theorem sub : Follows (M := M) Prim.sub := by
  intro F R h E σ τ hR args hk
  have ha := realArith_alike (F := F) hR RealTerm.sub hk
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals (try simp only [List.map_cons, List.map_nil, Filling.val, hk] at ha ⊢)
  all_goals first
    | exact ha
    | arith_case hR hk
    | (simp only [Prim.sub]; split <;> first | exact .ok hR | exact .fail hR)

end Prims

end Minify
