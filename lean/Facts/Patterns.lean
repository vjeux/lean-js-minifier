import Facts.Lists

/-!
# Primitives on patterns and Parse Nodes, with unknowns

CharSets, what the Unicode Character Database says about them, the characters of a text, and the nodes around a Parse Node (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## CharSets -/

theorem charSetElement_eq (h : Fills M F R) (hR : R σ τ) (v : Value M) : Prim.charSetElement τ (F.val v) = Prim.charSetElement σ v := by
  cases v with
  | list r => simp only [Filling.val, Prim.charSetElement, h.elems r hR, natsOf_eq]
  | math a => cases a with
    | int n => cases n <;> rfl
    | _ => rfl
  | sym r => by_unknown
  | _ => rfl

theorem charSetOf_eq (h : Fills M F R) (hR : R σ τ) : ∀ vs : List (Value M), Prim.charSetOf τ (vs.map F.val) = Prim.charSetOf σ vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, Prim.charSetOf, charSetElement_eq h hR, charSetOf_eq h hR vs]

/-- Lists of natural numbers, each a new one. -/
theorem newLists_alike (h : Fills M F R) : ∀ (ss : List (List Nat)) {σ τ : M.Store}, R σ τ →
    (Prim.newLists ss τ).1 = (Prim.newLists ss σ).1.map F.val ∧ R (Prim.newLists ss σ).2 (Prim.newLists ss τ).2
  | [], _, _, hR => ⟨rfl, hR⟩
  | s :: ss, σ, τ, hR => by
    have hr := h.alloc_ref n%"List" [] hR
    have hs := h.setElems (M.alloc σ n%"List" []).1 (s.map Prim.nat) (h.alloc n%"List" [] hR)
    rw [← hr, List.map_map, show F.val ∘ Prim.nat = (Prim.nat : Nat → Value M) from rfl] at hs
    have ih := newLists_alike h ss hs
    refine ⟨?_, ih.2⟩
    show Val.list (M.alloc τ n%"List" []).1 :: (Prim.newLists ss _).1 = _ :: _
    exact congr (congrArg _ (congrArg Val.list hr)) ih.1

theorem listOfLists_alike (h : Fills M F R) (hR : R σ τ) (ss : List (List Nat)) : Alike F R F.val (Prim.listOfLists ss σ) (Prim.listOfLists ss τ) := by
  have hl := newLists_alike h ss hR
  show Alike F R F.val (Prim.newList (Prim.newLists ss σ).1 (Prim.newLists ss σ).2) (Prim.newList (Prim.newLists ss τ).1 (Prim.newLists ss τ).2)
  rw [hl.1]
  exact newList_alike h hl.2 _

/-- The flags of a RegExp Record are Booleans, and an unknown is none. -/
theorem flagsOf_sound (h : Fills M F R) (hR : R σ τ) {rer : Ref} {fs : Bool × Bool} (hf : Prim.flagsOf σ rer = some fs) : Prim.flagsOf τ (F.addr rer) = some fs := by
  unfold Prim.flagsOf at hf ⊢
  simp only [h.field rer _ hR]
  split at hf
  · next hu hv hi => rw [hu, hv, hi]; exact hf
  · cases hf

/-! ## Names of the Unicode Character Database -/

theorem nameOf_eq (h : Fills M F R) (hR : R σ τ) {v : Value M} (hv : F.isUnknown v = false) : Prim.nameOf τ (F.val v) = Prim.nameOf σ v := by
  simp only [Prim.nameOf, codePointsVal_eq h hR hv]

theorem canonicalValue_eq (h : Fills M F R) (hR : R σ τ) {p v : Value M} (hp : F.isUnknown p = false) (hv : F.isUnknown v = false) :
    Prim.canonicalValue τ (F.val p) (F.val v) = Prim.canonicalValue σ p v := by
  simp only [Prim.canonicalValue, nameOf_eq h hR hp, nameOf_eq h hR hv]

/-! ## Parse Nodes -/

theorem names_eq : ∀ vs : List (Value M), Prim.names (vs.map F.val) = Prim.names vs
  | [] => rfl
  | v :: vs => by
    cases v with
    | enum x => simp only [List.map_cons, Filling.val, Prim.names, names_eq vs]
    | sym r => rw [List.map_cons]; by_unknown
    | _ => rfl

namespace Prims

theorem charSet : Follows (M := M) Prim.charSet := by
  intro F R h E σ τ hR args hk
  unfold Prim.charSet
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, charSetOf_eq h hR]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem onlyElement : Follows (M := M) Prim.onlyElement := by
  intro F R h E σ τ hR args hk
  unfold Prim.onlyElement
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact newNats_alike h hR _
    · exact .fail
  · exact .fail

theorem stringsByLength : Follows (M := M) Prim.stringsByLength := by
  intro F R h E σ τ hR args hk
  unfold Prim.stringsByLength
  split
  · exact listOfLists_alike h hR _
  · exact .fail

theorem charSetElements : Follows (M := M) Prim.charSetElements := by
  intro F R h E σ τ hR args hk
  unfold Prim.charSetElements
  split
  · exact listOfLists_alike h hR _
  · exact .fail

theorem extraWordCharacters : Follows (M := M) Prim.extraWordCharacters := by
  intro F R h E σ τ hR args hk
  unfold Prim.extraWordCharacters
  split
  · next rer A =>
    simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · next hf => rw [flagsOf_sound h hR hf]; exact .ok hR
    · exact .fail
  · exact .fail

theorem canonicalPropertyValue : Follows (M := M) Prim.canonicalPropertyValue := by
  intro F R h E σ τ hR args hk
  unfold Prim.canonicalPropertyValue
  split
  · simp only [List.map_cons, List.map_nil, canonicalValue_eq h hR hk.head hk.tail.head]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem charactersWithProperty : Follows (M := M) Prim.charactersWithProperty := by
  intro F R h E σ τ hR args hk
  unfold Prim.charactersWithProperty
  split
  · simp only [List.map_cons, List.map_nil, nameOf_eq h hR hk.head, canonicalValue_eq h hR hk.head hk.tail.head]
    split
    · split
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

theorem elementsWithProperty : Follows (M := M) Prim.elementsWithProperty := by
  intro F R h E σ τ hR args hk
  unfold Prim.elementsWithProperty
  split
  · simp only [List.map_cons, List.map_nil, nameOf_eq h hR hk.head]
    split
    · split
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

theorem characterIndex : Follows (M := M) Prim.characterIndex := by
  intro F R h E σ τ hR args hk
  unfold Prim.characterIndex
  split
  · next r unit =>
    simp only [List.map_cons, List.map_nil, Filling.val, Prim.indexIn, charactersOf, h.elems r hR, natsOf_eq]
    cases natsOf (M.elems σ r) with
    | none => exact .fail
    | some cs => exact .ok hR
  · exact .fail

theorem closest : Follows (M := M) Prim.closest := by
  intro F R h E σ τ hR args hk
  unfold Prim.closest
  split
  · next r t n =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, names_eq]
    split
    · exact closestOf_alike h hR _ t n
    · exact .fail
  · exact .fail

theorem emptyNode : Follows (M := M) Prim.emptyNode := by
  intro F R h E σ τ hR args hk
  unfold Prim.emptyNode
  split
  · next alt =>
    have hr := h.alloc_ref n%"Source Text" [(n%"Text", .text (M.strOfUnits []))] hR
    have hs := h.setField (M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))]).1 n%"Root"
      (.node (M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))]).1 (.node 0 alt 0 false 0 0 [] []))
      (h.alloc n%"Source Text" [(n%"Text", .text (M.strOfUnits []))] hR)
    have hn := Alike.ok (F := F) (to := F.val) (a := Val.node (M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))]).1 (.node 0 alt 0 false 0 0 [] [])) hs
    simp only [Filling.val, ← hr] at hn
    exact hn
  · exact .fail

end Prims

end Facts
