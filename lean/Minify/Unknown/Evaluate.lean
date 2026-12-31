import Minify.Unknown.Carried
import Minify.Unknown.Conditions

/-!
# Expressions and conditions, under other addresses

What an expression of lean-web's machine gives, and whether a condition holds, doesn't depend on where the cells are (spec 020 FR2). `coveredExp`
and `coveredTest` say of which ones it is proved: those whose primitives carry over (`carries?`) and whose predicates do (`asked`).
-/

namespace Minify

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M} {L : Locals M}

mutual
def coveredExp (M : Model) : Exp → Bool
  | .var _ | .lit _ | .closure _ _ => true
  | .list es | .record _ _ es | .childNodes es => coveredExps M es
  | .field e _ | .elements e | .asCompletion e => coveredExp M e
  | .index e i => coveredExp M e && coveredExp M i
  | .prim p es => (carries? M p).isSome && coveredExps M es
  | .same _ a b => coveredExp M a && coveredExp M b
  | .parse _ _ | .earlyErrors _ | .byValue _ _ => false
def coveredExps (M : Model) : List Exp → Bool
  | [] => true
  | e :: es => coveredExp M e && coveredExps M es
end

mutual
def coveredTest (M : Model) : Test → Bool
  | .is a b | .compare _ a b | .contains a b => coveredExp M a && coveredExp M b
  | .isOneOf a bs => coveredExp M a && coveredExps M bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => coveredExp M e
  | .not c => coveredTest M c
  | .and cs | .or cs => coveredTests M cs
  | .implies c d => coveredTest M c && coveredTest M d
  | .pred p es => asked p && coveredExps M es
  | .isByValue _ _ | .isAByValue _ _ | .compareByValue _ _ _ | .containsByValue _ _ => false
def coveredTests (M : Model) : List Test → Bool
  | [] => true
  | c :: cs => coveredTest M c && coveredTests M cs
end

/-! ## What expressions are made of -/

theorem capture_eq : ∀ is : List Nat, capture (F.locals L) is = (capture L is).map F.val
  | [] => rfl
  | i :: is => by simp only [capture, F.local?_locals, capture_eq is, List.map_cons]

/-- A Symbol, as a result. -/
theorem ok_sym (hF : F.Pure) (hR : R σ τ) (r : Ref) : Alike F R F.val (.ok (.sym r) σ) (.ok (.sym (F.addr r)) τ) := by
  have := Alike.ok (F := F) (to := F.val) (a := (.sym r : Value M)) hR
  rwa [hF.sym] at this

theorem readLocal_alike (hF : F.Pure) (hR : R σ τ) (v : Value M) : Alike F R F.val (readLocal v σ) (readLocal (F.val v) τ) := by
  cases v <;> first
    | exact .fail hR
    | exact .ok hR
    | (rw [hF.sym]; exact ok_sym hF hR _)

theorem readLiteral_alike (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (l : Lit) :
    Alike F R F.val (readLiteral (Prim.literal E σ l) σ) (readLiteral (Prim.literal (F.env E) τ l) τ) := by
  rw [literal_eq h hF hR]
  cases Prim.literal E σ l with
  | ok v => exact .ok hR
  | error e => exact .fail hR

theorem prependTo_alike {v : Value M} {x y : Res M (List (Value M))} (h : Alike F R (List.map F.val) x y) :
    Alike F R (List.map F.val) (prependTo v x) (prependTo (F.val v) y) := by
  cases h with
  | ok hR => exact .ok hR
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem andThen_alike {f g : M.Store → Res M (List (Value M))} {x y : Res M (Value M)} (h : Alike F R F.val x y)
    (hf : ∀ {σ τ}, R σ τ → Alike F R (List.map F.val) (f σ) (g τ)) : Alike F R (List.map F.val) (andThen f x) (andThen g y) := by
  cases h with
  | ok hR => exact prependTo_alike (hf hR)
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem makeList_alike (h : Fills M F R) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) : Alike F R F.val (makeList x) (makeList y) := by
  cases hx with
  | ok hR => exact newList_alike h hR _
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem completionField_alike (hR : R σ τ) (f t : Name) (v w : Value M) :
    Alike F R F.val (completionField f t v w σ) (completionField f t (F.val v) (F.val w) τ) := by
  unfold completionField
  repeat' split
  all_goals first
    | exact .ok hR
    | exact .fail hR

theorem getField_alike (h : Fills M F R) (hF : F.Pure) (f : Name) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Alike F R F.val (getField E f x) (getField (F.env E) f y) := by
  cases hx with
  | fail hR => exact .fail hR
  | unknown => exact .unknown
  | @ok v σ τ hR => cases v with
    | record r => exact fieldOf_alike h hR r f
    | obj r =>
      show Alike F R F.val (match internalMethodOf E σ r f with | .absent => .fail (.stuck f) σ | v => .ok v σ)
        (match internalMethodOf (F.env E) τ (F.addr r) f with | .absent => .fail (.stuck f) τ | v => .ok v τ)
      rw [internalMethodOf_eq h hF hR]
      generalize internalMethodOf E σ r f = v
      cases v <;> first
        | exact .fail hR
        | exact .ok hR
        | (rw [hF.sym]; exact ok_sym hF hR _)
    | sym r => rw [hF.sym]; exact fieldOf_alike h hR r f
    | completion t v w => exact completionField_alike hR f t v w
    | _ => exact .fail hR

theorem zip_fields : ∀ (fs : List Name) (vs : List (Value M)), fs.zip (vs.map F.val) = F.fields (fs.zip vs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, v :: vs => by
    show (f, F.val v) :: fs.zip (vs.map F.val) = (f, F.val v) :: F.fields (fs.zip vs)
    rw [zip_fields fs vs]

theorem makeCompletion_alike (hF : F.Pure) (hR : R σ τ) (fs : List (Name × Value M)) :
    Alike F R F.val (makeCompletion fs σ) (makeCompletion (F.fields fs) τ) := by
  unfold makeCompletion
  rw [F.find?_fields, F.find?_fields, F.find?_fields]
  generalize Ecma.find? n%"Type" fs = a, Ecma.find? n%"Value" fs = b, Ecma.find? n%"Target" fs = c
  rcases a with _ | a
  · exact .fail hR
  · cases a with
    | enum t =>
      rcases b with _ | b
      · exact .fail hR
      · cases b with
        | sym r =>
          rcases c with _ | c
          · simp only [Option.map_some, Option.map_none, hF.sym]; exact .fail hR
          · have := Alike.ok (F := F) (to := F.val) (a := (.completion t (.sym r) c : Value M)) hR
            simp only [Filling.val, hF _] at this
            simp only [Option.map_some, hF.sym]; exact this
        | completion _ _ _ => rcases c with _ | c <;> exact .fail hR
        | _ => rcases c with _ | c <;> first | exact .fail hR | exact .ok hR
    | sym r => simp only [Option.map_some, hF.sym]; exact .fail hR
    | _ => exact .fail hR

theorem makeRecord_alike (h : Fills M F R) (hF : F.Pure) (s : Name) (fs : List Name) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (makeRecord s fs x) (makeRecord s fs y) := by
  cases hx with
  | fail hR => exact .fail hR
  | unknown => exact .unknown
  | @ok vs σ τ hR =>
    simp only [makeRecord, zip_fields]
    split
    · exact makeCompletion_alike hF hR _
    · exact alloc_alike h hR s _ .record fun _ => rfl

theorem elements?_eq (hF : F.Pure) (v : Value M) : elements? (F.val v) = (elements? v).map F.addr := by
  cases v <;> first | rfl | (rw [hF.sym] <;> rfl)

theorem elementAt_alike (h : Fills M F R) (hF : F.Pure) (r : Ref) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Alike F R F.val (elementAt r x) (elementAt (F.addr r) y) := by
  cases hx with
  | fail hR => exact .fail hR
  | unknown => exact .unknown
  | @ok v σ τ hR => cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n =>
          simp only [Filling.val, elementAt, h.elem r n hR]
          cases M.elem σ r n with
          | none => exact .fail hR
          | some v => exact .ok hR
        | negSucc n => exact .fail hR
      | _ => exact .fail hR
    | sym r => rw [hF.sym]; exact .fail hR
    | _ => exact .fail hR

theorem elementsOf_alike (h : Fills M F R) (hF : F.Pure) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (elementsOf x) (elementsOf y) := by
  cases hx with
  | fail hR => exact .fail hR
  | unknown => exact .unknown
  | @ok v σ τ hR => cases v with
    | list r =>
      simp only [Filling.val, elementsOf, h.elems r hR, ← F.vals_eq]
      exact Alike.ok (a := (.rest (M.elems σ r) : Value M)) hR
    | sym r => rw [hF.sym]; exact .fail hR
    | interval a n d => exact .ok hR
    | _ => exact .fail hR

theorem childNodesOf_alike (hF : F.Pure) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (childNodesOf x) (childNodesOf y) := by
  cases hx with
  | fail hR => exact .fail hR
  | unknown => exact .unknown
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
    · exact .fail hR
    · cases v with
      | node t n =>
        show Alike F R F.val (.ok (.rest (Prim.presentKids t n.kids)) σ) (.ok (.rest (Prim.presentKids (F.addr t) n.kids)) τ)
        rw [presentKids_eq, ← F.vals_eq]
        exact Alike.ok (a := (.rest (Prim.presentKids t n.kids) : Value M)) hR
      | sym r => simp only [List.map_cons, List.map_nil, hF.sym]; exact .fail hR
      | _ => exact .fail hR
    · cases v <;> first | exact .fail hR | (simp only [List.map_cons, hF.sym]; exact .fail hR)

theorem toCompletion_alike (hF : F.Pure) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (toCompletion x) (toCompletion y) := by
  cases hx with
  | fail hR => exact .fail hR
  | unknown => exact .unknown
  | @ok v σ τ hR => cases v with
    | sym r =>
      have := Alike.ok (F := F) (to := F.val) (a := (.normal (.sym r) : Value M)) hR
      simp only [Val.normal, Filling.val, hF _] at this
      rw [hF.sym]; exact this
    | _ => exact .ok hR

theorem areOfOneType_eq (hF : F.Pure) (v w : Value M) : areOfOneType (F.val v) (F.val w) = areOfOneType v w := by
  cases v <;> first
    | (cases w <;> first | rfl | (rw [hF.sym] <;> rfl))
    | (rw [hF.sym]; cases w <;> first | rfl | (rw [hF.sym] <;> rfl))

theorem compared_eq (hF : F.Pure) (how : Sameness) (v w : Value M) : compared how (F.val v) (F.val w) = compared how v w := by
  have hs := isSame_eq hF v w
  unfold compared
  rw [areOfOneType_eq hF]
  refine congrArg (areOfOneType v w && ·) ?_
  cases how <;> first
    | rfl
    | (cases v <;> first
        | exact hs
        | (simp only [hF.sym] at hs ⊢; exact hs)
        | (cases w <;> first
            | rfl
            | exact hs
            | (simp only [hF.sym] at hs ⊢; exact hs)))

theorem compareTwoValues_alike (hF : F.Pure) (how : Sameness) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (compareTwoValues how x) (compareTwoValues how y) := by
  cases hx with
  | fail hR => exact .fail hR
  | unknown => exact .unknown
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
    · exact .fail hR
    · exact .fail hR
    · simp only [List.map_cons, List.map_nil, compareTwoValues, compared_eq hF]
      exact Alike.ok (a := (.bool (compared how v w) : Value M)) hR
    · exact .fail hR

/-! ## Expressions -/

mutual
theorem eval_alike (h : Fills M F R) (hF : F.Pure) : ∀ (e : Exp) {σ τ : M.Store}, coveredExp M e = true → R σ τ →
    Alike F R F.val (eval E L e σ) (eval (F.env E) (F.locals L) e τ)
  | .var i, _, _, _, hR => by simp only [eval, F.local?_locals]; exact readLocal_alike hF hR _
  | .lit l, _, _, _, hR => by simp only [eval]; exact readLiteral_alike h hF hR l
  | .closure a is, σ, _, _, hR => by
    simp only [eval, capture_eq, ← F.vals_eq]
    exact Alike.ok (a := (.closure a (capture L is) : Value M)) hR
  | .list es, _, _, hc, hR => by simp only [eval]; exact makeList_alike h (evalAll_alike h hF es hc hR)
  | .record s fs es, _, _, hc, hR => by simp only [eval]; exact makeRecord_alike h hF s fs (evalAll_alike h hF es hc hR)
  | .field e f, _, _, hc, hR => by simp only [eval]; exact getField_alike h hF f (eval_alike h hF e hc hR)
  | .index e i, _, _, hc, hR => by
    simp only [coveredExp, Bool.and_eq_true] at hc
    have he : Alike F R F.val (eval E L e _) (eval (F.env E) (F.locals L) e _) := eval_alike h hF e hc.1 hR
    simp only [eval]
    revert he
    generalize eval E L e _ = x, eval (F.env E) (F.locals L) e _ = y
    intro he
    cases he with
    | fail hR => exact .fail hR
    | unknown => exact .unknown
    | @ok v σ τ hR =>
      simp only [getElement, elements?_eq hF]
      cases elements? v with
      | none => exact .fail hR
      | some r => exact elementAt_alike h hF r (eval_alike h hF i hc.2 hR)
  | .prim p es, _, _, hc, hR => by
    simp only [coveredExp, Bool.and_eq_true] at hc
    have he : Alike F R (List.map F.val) (evalArgs E L es _) (evalArgs (F.env E) (F.locals L) es _) := evalArgs_alike h hF es hc.2 hR
    simp only [eval]
    revert he
    generalize evalArgs E L es _ = x, evalArgs (F.env E) (F.locals L) es _ = y
    intro he
    cases he with
    | fail hR => exact .fail hR
    | unknown => exact .unknown
    | ok hR => exact carries_of hc.1 h hF hR _
  | .elements e, _, _, hc, hR => by simp only [eval]; exact elementsOf_alike h hF (eval_alike h hF e hc hR)
  | .childNodes es, _, _, hc, hR => by simp only [eval]; exact childNodesOf_alike hF (evalArgs_alike h hF es hc hR)
  | .asCompletion e, _, _, hc, hR => by simp only [eval]; exact toCompletion_alike hF (eval_alike h hF e hc hR)
  | .same how a b, _, _, hc, hR => by
    simp only [coveredExp, Bool.and_eq_true] at hc
    simp only [eval]
    exact compareTwoValues_alike hF how (andThen_alike (eval_alike h hF a hc.1 hR) fun hR =>
      andThen_alike (eval_alike h hF b hc.2 hR) fun hR => Alike.ok (a := []) hR)
theorem evalAll_alike (h : Fills M F R) (hF : F.Pure) : ∀ (es : List Exp) {σ τ : M.Store}, coveredExps M es = true → R σ τ →
    Alike F R (List.map F.val) (evalAll E L es σ) (evalAll (F.env E) (F.locals L) es τ)
  | [], _, _, _, hR => by simp only [evalAll]; exact Alike.ok (a := []) hR
  | e :: es, _, _, hc, hR => by
    simp only [coveredExps, Bool.and_eq_true] at hc
    simp only [evalAll]
    exact andThen_alike (eval_alike h hF e hc.1 hR) fun hR => evalAll_alike h hF es hc.2 hR
theorem evalArgs_alike (h : Fills M F R) (hF : F.Pure) : ∀ (es : List Exp) {σ τ : M.Store}, coveredExps M es = true → R σ τ →
    Alike F R (List.map F.val) (evalArgs E L es σ) (evalArgs (F.env E) (F.locals L) es τ)
  | [], _, _, _, hR => by simp only [evalArgs]; exact Alike.ok (a := []) hR
  | e :: es, _, _, hc, hR => by
    simp only [coveredExps, Bool.and_eq_true] at hc
    have rest {σ τ : M.Store} (hR : R σ τ) : Alike F R (List.map F.val) (evalArgs E L es σ) (evalArgs (F.env E) (F.locals L) es τ) :=
      evalArgs_alike h hF es hc.2 hR
    cases e with
    | var i => simp only [evalArgs, F.local?_locals]; exact prependTo_alike (rest hR)
    | _ =>
      simp only [evalArgs]
      exact andThen_alike (eval_alike h hF _ hc.1 hR) fun hR => rest hR
end

/-! ## Conditions -/

theorem ofExcept_alike (hR : R σ τ) {x y : Except Fault Bool} (h : y = x) : Alike F R id (Res.ofExcept σ x) (Res.ofExcept τ y) := by
  rw [h]
  cases x with
  | ok b => exact Alike.ok (a := b) hR
  | error e => exact .fail hR

theorem about_alike {f g : Value M → M.Store → Except Fault Bool} {x y : Res M (Value M)} (h : Alike F R F.val x y)
    (hf : ∀ v {σ τ}, R σ τ → g (F.val v) τ = f v σ) : Alike F R id (about f x) (about g y) := by
  cases h with
  | ok hR => exact ofExcept_alike hR (hf _ hR)
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem aboutAll_alike {f g : List (Value M) → M.Store → Except Fault Bool} {x y : Res M (List (Value M))} (h : Alike F R (List.map F.val) x y)
    (hf : ∀ vs {σ τ}, R σ τ → g (vs.map F.val) τ = f vs σ) : Alike F R id (aboutAll f x) (aboutAll g y) := by
  cases h with
  | ok hR => exact ofExcept_alike hR (hf _ hR)
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem negate_alike {x y : Res M Bool} (h : Alike F R id x y) : Alike F R id (negate x) (negate y) := by
  cases h with
  | ok hR => rename_i b _ _; exact Alike.ok (a := !b) hR
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem ifTrue_alike {f g : M.Store → Res M Bool} {x y : Res M Bool} (h : Alike F R id x y) (hf : ∀ {σ τ}, R σ τ → Alike F R id (f σ) (g τ)) :
    Alike F R id (ifTrue f x) (ifTrue g y) := by
  cases h with
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact hf hR
    | false => exact Alike.ok (a := false) hR
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem ifFalse_alike {f g : M.Store → Res M Bool} {x y : Res M Bool} (h : Alike F R id x y) (hf : ∀ {σ τ}, R σ τ → Alike F R id (f σ) (g τ)) :
    Alike F R id (ifFalse f x) (ifFalse g y) := by
  cases h with
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact Alike.ok (a := true) hR
    | false => exact hf hR
  | fail hR => exact .fail hR
  | unknown => exact .unknown

theorem areSame_eq (hF : F.Pure) (vs : List (Value M)) (σ τ : M.Store) : areSame (vs.map F.val) τ = areSame vs σ := by
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | rfl
    | exact congrArg Except.ok (isSame_eq hF v w)

theorem compareTwo_eq (hF : F.Pure) (op : Compare) (vs : List (Value M)) (σ τ : M.Store) : compareTwo op (vs.map F.val) τ = compareTwo op vs σ := by
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | rfl
    | exact compareValues_eq hF op v w

theorem firstIsAmong_eq (hF : F.Pure) (vs : List (Value M)) (σ τ : M.Store) : firstIsAmong (vs.map F.val) τ = firstIsAmong vs σ := by
  cases vs with
  | nil => rfl
  | cons v vs => exact congrArg Except.ok (isAmong_eq hF v vs)

theorem onePresent_eq (hF : F.Pure) (vs : List (Value M)) (σ τ : M.Store) : onePresent (vs.map F.val) τ = onePresent vs σ := by
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> first
    | rfl
    | exact congrArg Except.ok (isPresent_eq hF v)

theorem natsOf_map (hF : F.Pure) : ∀ vs : List (Value M), natsOf (vs.map F.val) = natsOf vs
  | [] => rfl
  | v :: vs => by
    have ih := natsOf_map hF vs
    cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n => simp only [List.map_cons, Filling.val, natsOf, ih]
        | negSucc n => rfl
      | _ => rfl
    | sym r => rw [List.map_cons, hF.sym]; rfl
    | _ => rfl

theorem charSetElement_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : Prim.charSetElement τ (F.val v) = Prim.charSetElement σ v := by
  cases v with
  | list r => simp only [Filling.val, Prim.charSetElement, h.elems r hR, natsOf_map hF]
  | math a => cases a with
    | int n => cases n <;> rfl
    | _ => rfl
  | sym r => rw [hF.sym]; rfl
  | _ => rfl

theorem listHas_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (vs : List (Value M)) : listHas (vs.map F.val) τ = listHas vs σ := by
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · rfl
  · cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
  · cases v with
    | list r =>
      show Except.ok (isAmong (F.val w) (M.elems τ (F.addr r))) = Except.ok (isAmong w (M.elems σ r))
      rw [h.elems r hR, isAmong_eq hF]
    | charSet A =>
      simp only [List.map_cons, List.map_nil, Filling.val, listHas, charSetElement_eq h hF hR]
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym]; rfl
    | text s => cases w <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl) | (rename_i a; cases a <;> first | rfl | (rename_i n; cases n <;> rfl))
    | str s => cases w <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl) | (rename_i a; cases a <;> first | rfl | (rename_i n; cases n <;> rfl))
    | _ => rfl
  · cases v <;> cases w <;> first | rfl | (simp only [List.map_cons, hF.sym] <;> rfl) | (rename_i a; cases a <;> first | rfl | (rename_i n; cases n <;> rfl))

theorem hasFieldOf_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (f : Name) (v : Value M) : hasFieldOf f (F.val v) τ = hasFieldOf f v σ := by
  cases v with
  | record r => exact hasField_eq h hF hR r f
  | obj r => exact hasField_eq h hF hR r f
  | sym r => rw [hF.sym]; rfl
  | _ => rfl

theorem hasSlotOf_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (f : Name) (v : Value M) : hasSlotOf f (F.val v) τ = hasSlotOf f v σ := by
  cases v with
  | obj r => simp only [Filling.val, hasSlotOf, h.field r f hR, isThere_eq]
  | sym r => rw [hF.sym]; rfl
  | _ => rfl

theorem isOneOfAlts_eq (hF : F.Pure) (alts : List AltPattern) (v : Value M) (σ τ : M.Store) : isOneOfAlts alts (F.val v) τ = isOneOfAlts alts v σ := by
  cases v <;> first | rfl | (rw [hF.sym] <;> rfl)

theorem two_covered {a b : Exp} (h : (coveredExp M a && coveredExp M b) = true) : coveredExps M [a, b] = true := by
  simp only [Bool.and_eq_true] at h
  simp only [coveredExps, h.1, h.2, Bool.and_self]

mutual
theorem test_alike (h : Fills M F R) (hF : F.Pure) : ∀ (c : Test) {σ τ : M.Store}, coveredTest M c = true → R σ τ →
    Alike F R id (test E L c σ) (test (F.env E) (F.locals L) c τ)
  | .is a b, _, _, hc, hR => by simp only [test]; exact aboutAll_alike (evalAll_alike h hF _ (two_covered hc) hR) fun vs _ _ _ => areSame_eq hF vs _ _
  | .isOneOf a bs, _, _, hc, hR => by simp only [test]; exact aboutAll_alike (evalAll_alike h hF (a :: bs) hc hR) fun vs _ _ _ => firstIsAmong_eq hF vs _ _
  | .isA e t, _, _, hc, hR => by
    simp only [test, isAOf]
    exact about_alike (eval_alike h hF e hc hR) fun v _ _ hR => congrArg Except.ok (isAIn_eq h hF hR false t v)
  | .compare op a b, _, _, hc, hR => by
    simp only [test]; exact aboutAll_alike (evalAll_alike h hF _ (two_covered hc) hR) fun vs _ _ _ => compareTwo_eq hF op vs _ _
  | .not c, _, _, hc, hR => by simp only [test]; exact negate_alike (test_alike h hF c hc hR)
  | .and cs, _, _, hc, hR => by simp only [test]; exact testAll_alike h hF cs hc hR
  | .or cs, _, _, hc, hR => by simp only [test]; exact testAny_alike h hF cs hc hR
  | .implies c d, _, _, hc, hR => by
    simp only [coveredTest, Bool.and_eq_true] at hc
    simp only [test]
    exact ifFalse_alike (ifTrue_alike (test_alike h hF c hc.1 hR) fun hR => test_alike h hF d hc.2 hR) fun hR => Alike.ok (a := true) hR
  | .isPresent e, _, _, hc, hR => by
    simp only [test]
    exact aboutAll_alike (evalArgs_alike h hF [e] (by simp only [coveredTest] at hc; simp only [coveredExps, hc, Bool.and_self]) hR) fun vs _ _ _ => onePresent_eq hF vs _ _
  | .hasField e f, _, _, hc, hR => by simp only [test]; exact about_alike (eval_alike h hF e hc hR) fun v _ _ hR => hasFieldOf_eq h hF hR f v
  | .hasSlot e f, _, _, hc, hR => by simp only [test]; exact about_alike (eval_alike h hF e hc hR) fun v _ _ hR => hasSlotOf_eq h hF hR f v
  | .hasInternalMethod e m, _, _, hc, hR => by
    simp only [test]; exact about_alike (eval_alike h hF e hc hR) fun v _ _ hR => congrArg Except.ok (hasInternalMethod_eq h hF hR m v)
  | .contains a b, _, _, hc, hR => by simp only [test, containsOf]; exact aboutAll_alike (evalAll_alike h hF _ (two_covered hc) hR) fun vs _ _ hR => listHas_eq h hF hR vs
  | .isInstanceOf e alts, _, _, hc, hR => by simp only [test]; exact about_alike (eval_alike h hF e hc hR) fun v _ _ _ => isOneOfAlts_eq hF alts v _ _
  | .pred p es, _, _, hc, hR => by
    simp only [coveredTest, Bool.and_eq_true] at hc
    simp only [test]
    exact aboutAll_alike (evalAll_alike h hF es hc.2 hR) fun vs _ _ hR => predicate_eq h hF hR p hc.1 vs
theorem testAll_alike (h : Fills M F R) (hF : F.Pure) : ∀ (cs : List Test) {σ τ : M.Store}, coveredTests M cs = true → R σ τ →
    Alike F R id (testAll E L cs σ) (testAll (F.env E) (F.locals L) cs τ)
  | [], _, _, _, hR => by simp only [testAll]; exact Alike.ok (a := true) hR
  | c :: cs, _, _, hc, hR => by
    simp only [coveredTests, Bool.and_eq_true] at hc
    simp only [testAll]
    exact ifTrue_alike (test_alike h hF c hc.1 hR) fun hR => testAll_alike h hF cs hc.2 hR
theorem testAny_alike (h : Fills M F R) (hF : F.Pure) : ∀ (cs : List Test) {σ τ : M.Store}, coveredTests M cs = true → R σ τ →
    Alike F R id (testAny E L cs σ) (testAny (F.env E) (F.locals L) cs τ)
  | [], _, _, _, hR => by simp only [testAny]; exact Alike.ok (a := false) hR
  | c :: cs, _, _, hc, hR => by
    simp only [coveredTests, Bool.and_eq_true] at hc
    simp only [testAny]
    exact ifFalse_alike (test_alike h hF c hc.1 hR) fun hR => testAny_alike h hF cs hc.2 hR
end

end Minify
