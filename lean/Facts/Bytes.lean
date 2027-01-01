import Facts.Lists

/-!
# Primitives on bytes, with unknowns

The bytes of a Data Block are its elements, and those of a Number are a List. An unknown is no byte (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem bytesOf_eq (h : Fills M F R) (hR : R σ τ) (v : Value M) : Prim.bytesOf τ (F.val v) = Prim.bytesOf σ v := by
  cases v with
  | list r => simp only [Filling.val, Prim.bytesOf, h.elems r hR, natsOf_eq]
  | sym r => by_unknown
  | _ => rfl

theorem elementsAt_eq (h : Fills M F R) (hR : R σ τ) (r : Ref) : ∀ n i : Nat, Prim.elementsAt τ (F.addr r) n i = (Prim.elementsAt σ r n i).map (List.map F.val)
  | 0, _ => rfl
  | n + 1, i => by
    simp only [Prim.elementsAt, h.elem r i hR, elementsAt_eq h hR r n (i + 1)]
    cases M.elem σ r i <;> cases Prim.elementsAt σ r n (i + 1) <;> rfl

/-- A new block is a Record, and there is one in both stores or none. -/
theorem newBlock_cases (h : Fills M F R) (hR : R σ τ) (kind : Name) (args : List (Value M)) :
    (∃ r ρ ρ', Prim.newBlock kind args σ = .ok (.record r) ρ ∧ Prim.newBlock kind (args.map F.val) τ = .ok (.record (F.addr r)) ρ' ∧ R ρ ρ') ∨
      ∃ why ρ, Prim.newBlock kind args σ = .fail why ρ := by
  unfold Prim.newBlock
  split
  · next n =>
    simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · have hr := h.alloc_ref kind [] hR
      have hs := h.setElems (M.alloc σ kind []).1 (List.replicate n (Prim.nat 0)) (h.alloc kind [] hR)
      rw [List.map_replicate] at hs
      refine .inl ⟨(M.alloc σ kind []).1, _, _, rfl, ?_, hs⟩
      rw [← hr]; rfl
    · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

namespace Prims

theorem newDataBlock : Follows (M := M) Prim.newDataBlock := by
  intro F R h E σ τ hR args hk
  unfold Prim.newDataBlock
  rcases newBlock_cases h hR n%"Data Block" args with ⟨r, ρ, ρ', h₁, h₂, hR⟩ | ⟨why, ρ, h₁⟩
  · rw [h₁, h₂]; exact .ok (a := Val.record r) hR
  · rw [h₁]; exact .fail

theorem newSharedDataBlock : Follows (M := M) Prim.newSharedDataBlock := by
  intro F R h E σ τ hR args hk
  unfold Prim.newSharedDataBlock
  rcases newBlock_cases h hR n%"Shared Data Block" args with ⟨r, ρ, ρ', h₁, h₂, hR⟩ | ⟨why, ρ, h₁⟩
  · rw [h₁, h₂]
    have hr : (M.alloc ρ' n%"List" []).1 = F.addr (M.alloc ρ n%"List" []).1 := h.alloc_ref n%"List" [] hR
    have hl : M.length (M.alloc ρ' n%"List" []).2 (F.addr r) = M.length (M.alloc ρ n%"List" []).2 r := h.length r (h.alloc n%"List" [] hR)
    have hs := h.setField r n%"Writes" (.list (M.alloc ρ n%"List" []).1)
      (h.setElems (M.alloc ρ n%"List" []).1 (List.replicate (M.length (M.alloc ρ n%"List" []).2 r) (.rest [])) (h.alloc n%"List" [] hR))
    rw [List.map_replicate] at hs
    show Alike F R F.val (.ok (.record r) _) (.ok (.record (F.addr r)) (M.setField (M.setElems (M.alloc ρ' n%"List" []).2 (M.alloc ρ' n%"List" []).1
      (List.replicate (M.length (M.alloc ρ' n%"List" []).2 (F.addr r)) (.rest []))) (F.addr r) n%"Writes" (.list (M.alloc ρ' n%"List" []).1)))
    rw [hl, hr]
    exact .ok (a := Val.record r) hs
  · rw [h₁]; exact .fail

theorem bytesAt : Follows (M := M) Prim.bytesAt := by
  intro F R h E σ τ hR args hk
  unfold Prim.bytesAt
  split
  · next r i n =>
    simp only [List.map_cons, List.map_nil, Filling.val, elementsAt_eq h hR]
    cases Prim.elementsAt σ r n i with
    | none => exact .fail
    | some vs => exact newList_alike h hR vs
  · exact .fail

theorem floatFromBytes : Follows (M := M) Prim.floatFromBytes := by
  intro F R h E σ τ hR args hk
  unfold Prim.floatFromBytes
  split
  · simp only [List.map_cons, List.map_nil, bytesOf_eq h hR, show ∀ f, F.val (.enum f : Value M) = .enum f from fun _ => rfl]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem floatToBytes : Follows (M := M) Prim.floatToBytes := by
  intro F R h E σ τ hR args hk
  unfold Prim.floatToBytes
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact newNats_alike h hR _
    · exact .fail
  · exact .fail

theorem unsignedFromBytes : Follows (M := M) Prim.unsignedFromBytes := by
  intro F R h E σ τ hR args hk
  unfold Prim.unsignedFromBytes
  split
  · simp only [List.map_cons, List.map_nil, bytesOf_eq h hR]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem signedFromBytes : Follows (M := M) Prim.signedFromBytes := by
  intro F R h E σ τ hR args hk
  unfold Prim.signedFromBytes
  split
  · simp only [List.map_cons, List.map_nil, bytesOf_eq h hR]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem integerToBytes : Follows (M := M) Prim.integerToBytes := by
  intro F R h E σ τ hR args hk
  unfold Prim.integerToBytes
  split
  · exact newNats_alike h hR _
  · exact .fail

theorem base64 : Follows (M := M) Prim.base64 := by
  intro F R h E σ τ hR args hk
  unfold Prim.base64
  split
  · simp only [List.map_cons, List.map_nil, bytesOf_eq h hR, show ∀ s, F.val (.str s : Value M) = .str s from fun _ => rfl,
      show ∀ b, F.val (.bool b : Value M) = .bool b from fun _ => rfl]
    split
    · split
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

end Prims

end Facts
