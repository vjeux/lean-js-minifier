import Ecma.Machine.Prim.Run
import Facts.Alike

/-!
# Primitives on numbers, texts and Parse Nodes, with unknowns
-/

namespace Facts

open Ecma Ecma.Machine

/-- Goes through the values that something can be, where only those of the specification matter: an unknown is a value of the language. -/
macro "by_kind" v:ident : tactic => `(tactic| (cases $v:ident <;> first
  | rfl
  | (obtain ⟨⟨w, hw⟩, e⟩ := Filling.val_sym_lang _ _
     rw [e]
     cases w <;> first
       | (cases hw; done)
       | rfl)))

/-- The same for a Symbol that the goal has already. -/
macro "by_unknown" : tactic => `(tactic| (
  obtain ⟨⟨w, hw⟩, e⟩ := Filling.val_sym_lang _ _
  rw [e]
  cases w <;> first
    | (cases hw; done)
    | rfl))

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What the frames say -/

theorem Filling.env_prog (F : Filling M.toSorts) (E : Env M) : (F.env E).prog = E.prog := rfl

theorem aliasOf_frame (P : Machine.Program) (x : Name) (f : Frame M.toSorts) : aliasOf P x (F.frame f) = F.val (aliasOf P x f) := by
  cases f with
  | resumed c d => rfl
  | alg id pc L d =>
    simp only [aliasOf, Filling.frame]
    split
    · split
      · exact F.local?_locals ..
      · rfl
    · rfl

theorem text_val {β : Type} (v : Value M) (g : M.Str → β) (b : β) :
    (match F.val v with | .text s => g s | _ => b) = (match v with | .text s => g s | _ => b) := by by_kind v

theorem isOperator_env (E : Env M) : Prim.isOperator (F.env E) = Prim.isOperator E := by
  obtain ⟨P, callers, cx, ag⟩ := E
  cases callers with
  | nil => rfl
  | cons f fs => cases f with
    | resumed c d => rfl
    | alg id pc L d =>
      have := aliasOf_frame (F := F) P n%"opText" (.alg id pc L d)
      simp only [Prim.isOperator, Filling.env, List.map_cons, Filling.frame] at this ⊢
      split
      · rw [this]; exact text_val _ _ _
      · rfl

/-! ## Numbers -/

theorem bigOf_alike (hR : R σ τ) (n : Int) : Alike F R F.val (Prim.bigOf n σ : Res M (Value M)) (Prim.bigOf n τ) := by
  unfold Prim.bigOf
  split
  · exact .ok hR
  · exact .fail

theorem withRoom_alike (hR : R σ τ) (E : Env M) (op : BigIntOperator) (x y : Int) {f g : M.Store → Res M (Value M)}
    (hf : Alike F R F.val (f σ) (g τ)) : Alike F R F.val (Prim.withRoom E op x y f σ) (Prim.withRoom (F.env E) op x y g τ) := by
  unfold Prim.withRoom
  rw [isOperator_env]
  split
  · exact .fail
  · exact hf

theorem val_scaledTen (q : Rat) (e : Int) : F.val (Prim.scaledTen q e) = Prim.scaledTen q e := by
  unfold Prim.scaledTen
  split <;> rfl

theorem addDecimal_alike (hR : R σ τ) (p q : Rat) (e : Int) : Alike F R F.val (Prim.addDecimal p q e σ : Res M (Value M)) (Prim.addDecimal p q e τ) := by
  unfold Prim.addDecimal
  split
  · exact .ok hR
  · exact ok_same hR (val_scaledTen ..)
  · exact .fail

theorem bigPow_alike (hR : R σ τ) (a : Int) (n : Nat) : Alike F R F.val (Prim.bigPow a n σ : Res M (Value M)) (Prim.bigPow a n τ) := by
  unfold Prim.bigPow
  split
  · exact bigOf_alike hR _
  · exact bigOf_alike hR _
  · split
    · exact bigOf_alike hR _
    · exact .fail

theorem largePower_alike (hR : R σ τ) (a : Math) (e : Int) : Alike F R F.val (Prim.largePower a e σ : Res M (Value M)) (Prim.largePower a e τ) := by
  unfold Prim.largePower
  split
  · exact .ok hR
  · exact .fail

theorem nearestToReal_alike (hR : R σ τ) (x : RealTerm) : Alike F R F.val (Prim.nearestToReal x σ : Res M (Value M)) (Prim.nearestToReal x τ) := by
  unfold Prim.nearestToReal
  repeat' split
  all_goals first
    | exact .ok hR
    | exact .fail

/-! ## Source texts and Parse Nodes -/

theorem textOf_eq (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) : Prim.textOf τ (F.addr t) n = Prim.textOf σ t n := by
  unfold Prim.textOf
  rw [h.field t _ hR]
  exact text_val _ _ _

theorem unitsOfVals_eq : ∀ vs : List (Value M), Prim.unitsOfVals (vs.map F.val) = Prim.unitsOfVals vs
  | [] => rfl
  | v :: vs => by
    have ih := unitsOfVals_eq vs
    cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n => simp only [List.map_cons, Filling.val, Prim.unitsOfVals, ih]
        | negSucc n => rfl
      | _ => rfl
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [List.map_cons, e]
      cases w <;> first
        | (cases hw; done)
        | rfl
    | _ => rfl

theorem codePointsVal_eq (h : Fills M F R) (hR : R σ τ) {v : Value M} (hv : F.isUnknown v = false) :
    Prim.codePointsVal τ (F.val v) = Prim.codePointsVal σ v := by
  cases v with
  | list r => simp only [Filling.val, Prim.codePointsVal, h.elems r hR, unitsOfVals_eq]
  | node t n => simp only [Filling.val, Prim.codePointsVal, textOf_eq h hR]
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

theorem characterNumbers_eq (h : Fills M F R) (hR : R σ τ) {v : Value M} (hv : F.isUnknown v = false) :
    Prim.characterNumbers τ (F.val v) = Prim.characterNumbers σ v := by
  cases v with
  | str s => rfl
  | list r => exact codePointsVal_eq h hR hv
  | node t n => exact codePointsVal_eq h hR hv
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

theorem around_eq (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) : Prim.around τ (F.addr t) n = Prim.around σ t n := by
  unfold Prim.around
  rw [h.field t _ hR]
  generalize M.field σ t n%"Root" = v
  by_kind v

theorem nodes_map (t : Ref) (ns : List ParseNode) : ns.map (fun n => (.node (F.addr t) n : Value M)) = (ns.map (Val.node t)).map F.val := by
  rw [List.map_map]; rfl

theorem presentKids_eq (t : Ref) : ∀ ks : List ParseNode, (Prim.presentKids (F.addr t) ks : List (Value M)) = (Prim.presentKids t ks).map F.val
  | [] => rfl
  | k :: ks => by
    unfold Prim.presentKids
    split
    · rw [presentKids_eq t ks]; rfl
    · exact presentKids_eq t ks

theorem closestOf_alike (h : Fills M F R) (hR : R σ τ) (nts : List Name) (t : Ref) (n : ParseNode) :
    Alike F R F.val (Prim.closestOf nts t n σ) (Prim.closestOf nts (F.addr t) n τ) := by
  unfold Prim.closestOf
  rw [around_eq h hR]
  split
  · split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem nodeOfFrames_eq (P : Machine.Program) : ∀ fs : List (Frame M.toSorts), Prim.nodeOfFrames P (fs.map F.frame) = (Prim.nodeOfFrames P fs).map F.val
  | [] => rfl
  | .resumed c d :: fs => nodeOfFrames_eq P fs
  | .alg id pc L d :: fs => by
    simp only [List.map_cons, Filling.frame, Prim.nodeOfFrames]
    split
    · split
      · simp only [Option.map_some, Option.some.injEq]
        show (L.toList.map F.val).getD _ .absent = _
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        generalize L.toList[(_ : Nat)]? = o
        cases o <;> rfl
      · exact nodeOfFrames_eq P fs
    · exact nodeOfFrames_eq P fs

/-! ## Strings -/

theorem strOfPart_eq (h : Fills M F R) (hR : R σ τ) {v : Value M} (hv : F.isUnknown v = false) : Prim.strOfPart τ (F.val v) = Prim.strOfPart σ v := by
  cases v with
  | list r => simp only [Filling.val, Prim.strOfPart, h.elems r hR, unitsOfVals_eq]
  | sym r => rw [F.val_known hv]; rfl
  | math a => cases a with
    | int n => cases n <;> rfl
    | _ => rfl
  | _ => rfl

theorem partLength_eq (h : Fills M F R) (hR : R σ τ) {v : Value M} (hv : F.isUnknown v = false) : Prim.partLength τ (F.val v) = Prim.partLength σ v := by
  cases v with
  | list r => exact h.length r hR
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

theorem strsOfParts_eq (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)}, Known F vs → Prim.strsOfParts τ (vs.map F.val) = Prim.strsOfParts σ vs
  | [], _ => rfl
  | v :: vs, hk => by simp only [List.map_cons, Prim.strsOfParts, strOfPart_eq h hR hk.head, strsOfParts_eq h hR hk.tail]

theorem partsLength_eq (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)}, Known F vs → Prim.partsLength τ (vs.map F.val) = Prim.partsLength σ vs
  | [], _ => rfl
  | v :: vs, hk => by simp only [List.map_cons, Prim.partsLength, partLength_eq h hR hk.head, partsLength_eq h hR hk.tail]

namespace Prims

theorem stringConcat : Follows (M := M) Prim.stringConcat := by
  intro F R h E σ τ hR args hk
  unfold Prim.stringConcat
  rw [partsLength_eq h hR hk, strsOfParts_eq h hR hk]
  split
  · split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem toString : Follows (M := M) Prim.toString := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · have one (ρ : M.Store) (u : Value M) (hu : ∀ s, u ≠ .text s) (E : Env M) : Prim.toString E [u] ρ =
        match Prim.tooLong M (Prim.partLength ρ u), Prim.strOfPart ρ u with
        | none, some s => Prim.pure (.str s) ρ
        | some why, _ => .fail why ρ
        | none, none => Prim.badArgs ρ := by
      cases u <;> first
        | rfl
        | exact absurd rfl (hu _)
    by_cases ht : ∃ s, v = .text s
    · obtain ⟨s, rfl⟩ := ht; exact .ok hR
    · have hv : ∀ s, v ≠ .text s := fun s e => ht ⟨s, e⟩
      have hv' : ∀ s, F.val v ≠ .text s := by
        intro s e
        cases v <;> first
          | exact absurd rfl (hv _)
          | (cases e; done)
          | (rw [F.val_known hk.head] at e; cases e)
      rw [List.map_cons, List.map_nil, one σ v hv, one τ _ hv', partLength_eq h hR hk.head, strOfPart_eq h hR hk.head]
      split
      · exact .ok hR
      · exact .fail
      · exact .fail
  · cases v <;> first
      | exact .fail
      | (rw [List.map_cons, F.val_known hk.head]; exact .fail)

theorem codePoint : Follows (M := M) Prim.codePoint := by
  intro F R h E σ τ hR args hk
  have he (t : Ref) (n : ParseNode) := codePointsVal_eq h hR (v := .node t n) rfl
  simp only [Filling.val] at he
  prim_with h hR hk [Prim.codePoint, he]

theorem codePoints : Follows (M := M) Prim.codePoints := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact .fail
  · show Alike F R F.val (match Prim.codePointsVal σ v with | some cps => Prim.newList (cps.map Prim.nat) σ | none => Prim.badArgs σ)
      (match Prim.codePointsVal τ (F.val v) with | some cps => Prim.newList (cps.map Prim.nat) τ | none => Prim.badArgs τ)
    rw [codePointsVal_eq h hR hk.head]
    split
    · exact newList_alike' h hR (by rw [List.map_map]; rfl)
    · exact .fail
  · exact .fail

theorem codePointCountExcluding : Follows (M := M) Prim.codePointCountExcluding := by
  intro F R h E σ τ hR args hk
  have he (t : Ref) (n : ParseNode) := codePointsVal_eq h hR (v := .node t n) rfl
  simp only [Filling.val] at he
  prim_with h hR hk [Prim.codePointCountExcluding, he]

theorem codeUnits : Follows (M := M) Prim.codeUnits := by
  intro F R h E σ τ hR args hk
  peel 4
  all_goals first
    | (reduce_sides; results; exact .fail)
    | exact newList_alike' h hR (by rw [List.map_map]; rfl)
    | (rw [List.map_cons, F.val_known hk.head]; exact .fail)

theorem codeUnitsAsCodePoints : Follows (M := M) Prim.codeUnitsAsCodePoints := by
  intro F R h E σ τ hR args hk
  peel 4
  all_goals first
    | (reduce_sides; results; exact .fail)
    | exact newList_alike' h hR (by rw [List.map_map]; rfl)
    | (rw [List.map_cons, F.val_known hk.head]; exact .fail)

theorem sourceText : Follows (M := M) Prim.sourceText := by
  intro F R h E σ τ hR args hk
  prim_with h hR hk [Prim.sourceText, textOf_eq h hR]

theorem children : Follows (M := M) Prim.children := by
  intro F R h E σ τ hR args hk
  prim_with h hR hk [Prim.children, presentKids_eq]

theorem itemsIn : Follows (M := M) Prim.itemsIn := by
  intro F R h E σ τ hR args hk
  prim_with h hR hk [Prim.itemsIn, nodes_map]

theorem nodesIn : Follows (M := M) Prim.nodesIn := by
  intro F R h E σ τ hR args hk
  prim_with h hR hk [Prim.nodesIn, nodes_map]

theorem legacyFunctionsAndLabelled : Follows (M := M) Prim.legacyFunctionsAndLabelled := by
  intro F R h E σ τ hR args hk
  prim_with h hR hk [Prim.legacyFunctionsAndLabelled, nodes_map]

theorem parent : Follows (M := M) Prim.parent := by
  intro F R h E σ τ hR args hk
  prim_with h hR hk [Prim.parent, around_eq h hR]

theorem enclosing : Follows (M := M) Prim.enclosing := by
  intro F R h E σ τ hR args hk
  peel 6
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals first
    | (reduce_sides; results; exact .fail)
    | (simp only [List.map_cons, List.map_nil, Filling.val, Prim.enclosing]; exact closestOf_alike h hR _ _ _)
    | (simp only [List.map_cons, Filling.val, hk]; exact .fail)

theorem evaluatedNode : Follows (M := M) Prim.evaluatedNode := by
  intro F R h E σ τ hR args hk
  rcases args with _ | ⟨v, vs⟩
  · show Alike F R F.val (match Prim.nodeOfFrames E.prog E.callers with | some v => Prim.pure v σ | none => .fail (.stuck n%"nothing evaluated") σ)
      (match Prim.nodeOfFrames E.prog (E.callers.map F.frame) with | some v => Prim.pure v τ | none => .fail (.stuck n%"nothing evaluated") τ)
    rw [nodeOfFrames_eq]
    cases Prim.nodeOfFrames E.prog E.callers with
    | none => exact .fail
    | some v => exact .ok hR
  · exact .fail

theorem digits : Follows (M := M) Prim.digits := by
  intro F R h E σ τ hR args hk
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals first
    | (reduce_sides; results; exact .fail)
    | exact newList_alike' h hR (by rw [List.map_map]; rfl)
    | (simp only [List.map_cons, Filling.val, hk]; exact .fail)

theorem shortestDigits : Follows (M := M) Prim.shortestDigits := by
  intro F R h E σ τ hR args hk
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
  all_goals first
    | (reduce_sides; results; exact .fail)
    | exact newList_alike' h hR rfl
    | (simp only [List.map_cons, Filling.val, hk]; exact .fail)

theorem toNumber : Follows (M := M) Prim.toNumber := by
  intro F R h E σ τ hR args hk
  peel 3
  all_goals first
    | (reduce_sides; results; exact .fail)
    | exact .ok hR
    | exact nearestToReal_alike hR _
    | (rw [List.map_cons, F.val_known hk.head]; exact .fail)

end Prims

end Facts
