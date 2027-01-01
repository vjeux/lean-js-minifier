import Facts.Carried
import Facts.Concat
import Facts.Conditions
import Facts.Parsing
import Facts.Questions

/-!
# Expressions with unknowns

`Knowledge.eval` gives what an expression of lean-web's machine gives, when some values are not known. It computes as the machine does, with the machine's own
functions, as long as no unknown is looked into. Where one is, it asks what is known of it, and refuses when that isn't enough (spec 025 FR2). What it gives is right
for all values that the unknowns can have, and wherever the cells of the store are (`eval_alike`).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model}

/-! ## What is asked of unknowns -/

/-- The result, when it is no unknown. -/
def Knowledge.only (K : Knowledge M.toSorts) : Res M (Value M) → Res M (Value M)
  | .ok v σ => match K.of v with
    | none => .ok v σ
    | some _ => .fail unknownFault σ
  | r => r

/-- A part of a concatenation as a String or an unknown, and how many code units it has at most. -/
def Knowledge.part (K : Knowledge M.toSorts) (σ : M.Store) (v : Value M) : Option (Value M × Nat) :=
  match K.of v with
  | some (.string most) => some (v, most)
  | some .number => none
  | none => (Prim.strOfPart σ v).map fun s => (.str s, Prim.partLength σ v)

/-- The same of some parts, and how many code units they have together. -/
def Knowledge.parts (K : Knowledge M.toSorts) (σ : M.Store) : List (Value M) → Option (List (Value M) × Nat)
  | [] => some ([], 0)
  | v :: vs => match K.part σ v, K.parts σ vs with
    | some (p, n), some (ps, m) => some (p :: ps, n + m)
    | _, _ => none

/-- A string-concatenation in which some parts are unknown. -/
def Knowledge.concat (K : Knowledge M.toSorts) (vs : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match K.parts σ vs with
  | some (ps, n) => match Nat.ble n M.limits.stringLength, K.join ps with
    | true, .ok v => .ok v σ
    | _, _ => .fail unknownFault σ
  | none => .fail unknownFault σ

/-- A primitive of evaluated arguments: what stands for it in a run with unknowns (`carried`). Texts that aren't all known still have a string-concatenation. -/
def Knowledge.runPrim (K : Knowledge M.toSorts) (p : Notation.Prim) (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => match p, K.clears vs with
    | .stringConcat, false => K.concat vs σ
    | _, _ => (carried M p).run K E vs σ
  | .fail why σ => .fail why σ

/-- Whether the Numbers among the arguments of a primitive count by their value (`Prim.runByValue`). -/
def countsByValue (p : Notation.Prim) (vs : List (Value M)) : Bool := isOfMathematicalValues p || isArithmetic p && vs.any isMathematical

/-- A primitive of evaluated arguments, by value. What an unknown counts for depends on which one it is. -/
def Knowledge.runPrimByValue (K : Knowledge M.toSorts) (p : Notation.Prim) (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => match K.clears vs || !countsByValue p vs with
    | true => K.runPrim p E (.ok (operands p vs) σ)
    | false => .fail unknownFault σ
  | .fail why σ => .fail why σ

/-- The type of the language that a value has (§6.1), as a number. -/
def languageType : Value M → Option Nat
  | .undefined => some 0 | .null => some 1 | .bool _ => some 2 | .str _ => some 3 | .sym _ => some 4 | .num _ => some 5 | .big _ => some 6 | .obj _ => some 7
  | _ => none

def Knowledge.typeOf (K : Knowledge M.toSorts) (v : Value M) : Option Nat :=
  match K.of v with
  | some .number => some 5
  | some (.string _) => some 3
  | none => languageType v

/-- What a comparison of §7.2 says, when that is known: by the types, or by what is known of two Numbers or two Strings. -/
def Knowledge.compared (K : Knowledge M.toSorts) (how : Sameness) (v w : Value M) : Told M.toSorts Bool :=
  match K.clear v && K.clear w with
  | true => .ok (Machine.compared how v w)
  | false => match K.typeOf v, K.typeOf w with
    | some a, some b => match Nat.beq a b, how with
      | false, _ => .ok false
      | true, .type => .ok true
      | true, how => K.comparedUnknown how v w
    | _, _ => .error none

def Knowledge.compareTwo (K : Knowledge M.toSorts) (how : Sameness) : Res M (List (Value M)) → Res M (Value M)
  | .ok [v, w] σ => match K.compared how v w with
    | .ok b => .ok (.bool b) σ
    | .error _ => .fail unknownFault σ
  | .ok _ σ => .fail unknownFault σ
  | .fail why σ => .fail why σ

mutual
/-- The value of an expression, and the store after it. -/
def Knowledge.eval (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : Exp → M.Store → Res M (Value M)
  | .var i, σ => readLocal (local? L i) σ
  | .lit l, σ => readLiteral (Prim.literal E σ l) σ
  | .list es, σ => makeList (K.evalAll E L es σ)
  | .record s fs es, σ => makeRecord s fs (K.evalAll E L es σ)
  | .field e f, σ => getField E f (K.only (K.eval E L e σ))
  | .index e i, σ => getElement (K.eval E L i) (K.eval E L e σ)
  | .prim p es, σ => K.runPrim p E (K.evalArgs E L es σ)
  | .closure a is, σ => .ok (.closure a (capture L is)) σ
  | .elements e, σ => elementsOf (K.eval E L e σ)
  | .childNodes es, σ => childNodesOf (K.evalArgs E L es σ)
  | .asCompletion e, σ => toCompletion (K.eval E L e σ)
  | .same how a b, σ => K.compareTwo how (andThen (fun σ => andThen (.ok []) (K.eval E L b σ)) (K.eval E L a σ))
  | .byValue p es, σ => K.runPrimByValue p E (K.evalArgs E L es σ)
  | .parse e g, σ => parseValues E (andThen (fun σ => andThen (.ok []) (K.eval E L g σ)) (K.eval E L e σ))
  | .earlyErrors e, σ => earlyErrorsOf E.prog (K.eval E L e σ)
/-- The values of expressions, from left to right. -/
def Knowledge.evalAll (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | e :: es, σ => andThen (K.evalAll E L es) (K.eval E L e σ)
/-- The values of arguments. An optional parameter that is not present can be passed on. -/
def Knowledge.evalArgs (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | .var i :: es, σ => prependTo (local? L i) (K.evalArgs E L es σ)
  | e :: es, σ => andThen (K.evalArgs E L es) (K.eval E L e σ)
end

/-- "`xs` contains `x`" -/
def Knowledge.listHas (K : Knowledge M.toSorts) (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match vs with
  | [.list r, v] => orRefuse (K.isOneOf v (M.elems σ r)).toOption
  | vs => Machine.listHas vs σ

/-- "`a` is one of" the others. -/
def Knowledge.firstIsAmong (K : Knowledge M.toSorts) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | v :: ws => orRefuse (K.isOneOf v ws).toOption
  | _ => badTest

/-- "`xs` contains `x`", by value. -/
def Knowledge.listHasByValue (K : Knowledge M.toSorts) (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match vs with
  | [.list r, v] => orRefuse (K.amongIn true v (M.elems σ r))
  | vs => K.listHas vs σ

/-- "`a` is one of" the others, by value. -/
def Knowledge.firstIsAmongByValue (K : Knowledge M.toSorts) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | v :: ws => orRefuse (K.amongIn true v ws)
  | _ => badTest

/-- "`a` is `b`" -/
def Knowledge.areSame (K : Knowledge M.toSorts) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v, w] => orRefuse (K.isIt v w).toOption
  | _ => badTest

/-- "`a` < `b`" and the like. What is known is compared as the machine does it. -/
def Knowledge.compareOrder (K : Knowledge M.toSorts) (op : Compare) (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match Machine.compareTwo op vs σ, vs with
  | .ok b, _ => .ok b
  | .error _, [v, w] => match K.isNumber v && K.isNumber w with
    | true => orRefuse (K.isOrdered op v w).toOption
    | false => .error unknownFault
  | .error _, _ => .error unknownFault

mutual
/-- Whether a condition holds, and the store after it. -/
def Knowledge.test (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : Test → M.Store → Res M Bool
  | .is a b, σ => aboutAll K.areSame (K.evalAll E L [a, b] σ)
  | .isOneOf a bs, σ => aboutAll K.firstIsAmong (K.evalAll E L (a :: bs) σ)
  | .isA e t, σ => about (fun v σ => orRefuse (K.isA E σ t v)) (K.eval E L e σ)
  | .compare op a b, σ => aboutAll (K.compareOrder op) (K.evalAll E L [a, b] σ)
  | .not c, σ => negate (K.test E L c σ)
  | .and cs, σ => K.testAll E L cs σ
  | .or cs, σ => K.testAny E L cs σ
  | .implies c d, σ => ifFalse (fun σ => .ok true σ) (ifTrue (K.test E L d) (K.test E L c σ))
  | .isPresent e, σ => aboutAll onePresent (K.evalArgs E L [e] σ)
  | .hasField e f, σ => about (hasFieldOf f) (K.eval E L e σ)
  | .hasSlot e f, σ => about (hasSlotOf f) (K.eval E L e σ)
  | .hasInternalMethod e m, σ => about (fun v σ => .ok (hasInternalMethod E σ m v)) (K.eval E L e σ)
  | .contains xs x, σ => aboutAll K.listHas (K.evalAll E L [xs, x] σ)
  | .isInstanceOf e alts, σ => about (isOneOfAlts alts) (K.eval E L e σ)
  | .pred p es, σ => aboutAll (fun vs σ => K.asks E σ p vs) (K.evalAll E L es σ)
  | .isByValue a bs, σ => aboutAll K.firstIsAmongByValue (K.evalAll E L (a :: bs) σ)
  | .isAByValue e t, σ => about (fun v σ => orRefuse (K.isAIn true E σ t v)) (K.eval E L e σ)
  | .compareByValue op a b, σ => aboutAll (Machine.compareTwoByValue op) (K.evalAll E L [a, b] σ)
  | .containsByValue xs x, σ => aboutAll K.listHasByValue (K.evalAll E L [xs, x] σ)
/-- Whether all the conditions hold. -/
def Knowledge.testAll (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok true σ
  | c :: cs, σ => ifTrue (K.testAll E L cs) (K.test E L c σ)
/-- Whether one of the conditions holds. -/
def Knowledge.testAny (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok false σ
  | c :: cs, σ => ifFalse (K.testAny E L cs) (K.test E L c σ)
end

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M} {L : Locals M}

/-! ## What expressions are made of -/

theorem capture_eq : ∀ is : List Nat, capture (F.locals L) is = (capture L is).map F.val
  | [] => rfl
  | i :: is => by simp only [capture, F.local?_locals, capture_eq is, List.map_cons]

theorem readLocal_there {v : Value M} (h : v ≠ .absent) (σ : M.Store) : readLocal v σ = .ok v σ := by cases v <;> first | rfl | exact absurd rfl h

theorem readLocal_alike (hR : R σ τ) (v : Value M) : Alike F R F.val (readLocal v σ) (readLocal (F.val v) τ) := by
  by_cases h : v = .absent
  · subst h; exact .fail
  · rw [readLocal_there h, readLocal_there fun e => h ((F.val_absent_iff v).1 e)]; exact .ok hR

theorem readLiteral_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (l : Lit) :
    Alike F R F.val (readLiteral (Prim.literal E σ l) σ) (readLiteral (Prim.literal (F.env E) τ l) τ) := by
  rw [literal_eq h hF hR]
  cases Prim.literal E σ l with
  | ok v => exact .ok hR
  | error e => exact .fail

theorem prependTo_alike {v : Value M} {x y : Res M (List (Value M))} (h : Alike F R (List.map F.val) x y) :
    Alike F R (List.map F.val) (prependTo v x) (prependTo (F.val v) y) := by
  cases h with
  | ok hR => exact .ok hR
  | fail => exact .fail

theorem andThen_alike {f g : M.Store → Res M (List (Value M))} {x y : Res M (Value M)} (h : Alike F R F.val x y)
    (hf : ∀ {σ τ}, R σ τ → Alike F R (List.map F.val) (f σ) (g τ)) : Alike F R (List.map F.val) (andThen f x) (andThen g y) := by
  cases h with
  | ok hR => exact prependTo_alike (hf hR)
  | fail => exact .fail

theorem makeList_alike (h : Fills M F R) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) : Alike F R F.val (makeList x) (makeList y) := by
  cases hx with
  | ok hR => exact newList_alike h hR _
  | fail => exact .fail

theorem only_alike {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (K.only x) y ∧ ∀ v σ, K.only x = .ok v σ → K.of v = none := by
  cases hx with
  | fail => exact ⟨.fail, fun _ _ h => by cases h⟩
  | @ok v σ τ hR =>
    cases hv : K.of v with
    | some s => simp only [Knowledge.only, hv]; exact ⟨.fail, fun _ _ h => by cases h⟩
    | none => simp only [Knowledge.only, hv]; exact ⟨.ok hR, fun _ _ h => by cases h; exact hv⟩

theorem completionField_alike (hR : R σ τ) (f t : Name) (v w : Value M) :
    Alike F R F.val (completionField f t v w σ) (completionField f t (F.val v) (F.val w) τ) := by
  unfold completionField
  repeat' split
  all_goals first
    | exact .ok hR
    | exact .fail

/-- What is there, as a result, and nothing where nothing is. -/
theorem there_alike (hF : F.Knows K) (hR : R σ τ) (f : Name) (v : Value M) :
    Alike F R F.val (match v with | .absent => .fail (.stuck f) σ | v => .ok v σ) (match F.val v with | .absent => .fail (.stuck f) τ | v => .ok v τ) := by
  cases v with
  | sym r =>
    have := Alike.ok (F := F) (to := F.val) (a := (.sym r : Value M)) hR
    rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at this ⊢ <;> exact this
  | absent => exact .fail
  | _ => exact .ok hR

theorem getField_alike (h : Fills M F R) (hF : F.Knows K) (f : Name) {x y : Res M (Value M)} (hx : Alike F R F.val x y) (hn : ∀ v σ, x = .ok v σ → K.of v = none) :
    Alike F R F.val (getField E f x) (getField (F.env E) f y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | record r => exact fieldOf_alike h hR r f
    | obj r =>
      show Alike F R F.val (match internalMethodOf E σ r f with | .absent => .fail (.stuck f) σ | v => .ok v σ)
        (match internalMethodOf (F.env E) τ (F.addr r) f with | .absent => .fail (.stuck f) τ | v => .ok v τ)
      rw [internalMethodOf_eq h hF hR]
      exact there_alike hF hR f _
    | sym r => rw [hF.sym (hn _ _ rfl)]; exact fieldOf_alike h hR r f
    | completion t v w => exact completionField_alike hR f t v w
    | _ => exact .fail

theorem zip_fields : ∀ (fs : List Name) (vs : List (Value M)), fs.zip (vs.map F.val) = F.fields (fs.zip vs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, v :: vs => by
    show (f, F.val v) :: fs.zip (vs.map F.val) = (f, F.val v) :: F.fields (fs.zip vs)
    rw [zip_fields fs vs]

/-- An unknown is no Completion Record, and one stays one. -/
theorem isCompletion_val (hF : F.Knows K) {v : Value M} (hv : ∀ t a b, v ≠ .completion t a b) (t : Name) (a b : Value M) : F.val v ≠ .completion t a b := by
  intro e
  cases v <;> first
    | exact hv _ _ _ rfl
    | (cases e; done)
    | (rcases hF.cases _ with e' | ⟨_, e'⟩ | ⟨_, e'⟩ <;> rw [e'] at e <;> cases e)

theorem makeCompletion_ok {fs : List (Name × Value M)} {t : Name} {v w : Value M} (ha : Ecma.find? n%"Type" fs = some (.enum t)) (hb : Ecma.find? n%"Value" fs = some v)
    (hc : Ecma.find? n%"Target" fs = some w) (hv : ∀ t a b, v ≠ .completion t a b) (σ : M.Store) : makeCompletion fs σ = .ok (.completion t v w) σ := by
  unfold makeCompletion
  rw [ha, hb, hc]
  cases v <;> first
    | rfl
    | exact absurd rfl (hv _ _ _)

theorem makeCompletion_alike (hF : F.Knows K) (hR : R σ τ) (fs : List (Name × Value M)) :
    Alike F R F.val (makeCompletion fs σ) (makeCompletion (F.fields fs) τ) := by
  cases hm : makeCompletion fs σ with
  | fail => exact .fail
  | ok v σ' =>
    unfold makeCompletion at hm
    split at hm
    · cases hm
    · next t v w hv ha hb hc =>
      cases hm
      rw [makeCompletion_ok (t := t) (v := F.val v) (w := F.val w) (by rw [F.find?_fields, ha]; rfl) (by rw [F.find?_fields, hb]; rfl) (by rw [F.find?_fields, hc]; rfl)
        (isCompletion_val hF fun a b c e => hv a b c (by rw [e])) τ]
      exact Alike.ok (a := (.completion t v w : Value M)) hR
    · cases hm

theorem makeRecord_alike (h : Fills M F R) (hF : F.Knows K) (s : Name) (fs : List Name) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (makeRecord s fs x) (makeRecord s fs y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    simp only [makeRecord, zip_fields]
    split
    · exact makeCompletion_alike hF hR _
    · exact alloc_alike h hR s _ .record fun _ => rfl

theorem elements?_eq (hF : F.Knows K) (v : Value M) : elements? (F.val v) = (elements? v).map F.addr := by by_value v hF

theorem elementAt_alike (h : Fills M F R) (r : Ref) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Alike F R F.val (elementAt r x) (elementAt (F.addr r) y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n =>
          simp only [Filling.val, elementAt, h.elem r n hR]
          cases M.elem σ r n with
          | none => exact .fail
          | some v => exact .ok hR
        | negSucc n => exact .fail
      | _ => exact .fail
    | _ => exact .fail

theorem elementsOf_alike (h : Fills M F R) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (elementsOf x) (elementsOf y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | list r =>
      simp only [Filling.val, elementsOf, h.elems r hR, ← F.vals_eq]
      exact Alike.ok (a := (.rest (M.elems σ r) : Value M)) hR
    | interval a n d => exact .ok hR
    | _ => exact .fail

theorem childNodesOf_alike {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) : Alike F R F.val (childNodesOf x) (childNodesOf y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
    · exact .fail
    · cases v with
      | node t n =>
        show Alike F R F.val (.ok (.rest (Prim.presentKids t n.kids)) σ) (.ok (.rest (Prim.presentKids (F.addr t) n.kids)) τ)
        rw [presentKids_eq, ← F.vals_eq]
        exact Alike.ok (a := (.rest (Prim.presentKids t n.kids) : Value M)) hR
      | _ => exact .fail
    · cases v <;> exact .fail

theorem toCompletion_alike (hF : F.Knows K) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (toCompletion x) (toCompletion y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | sym r =>
      rw [show toCompletion (.ok (F.val (.sym r)) τ) = .ok (F.val (.normal (.sym r) : Value M)) τ from by
        show _ = (Res.ok (.normal (F.val (.sym r))) τ : Res M (Value M))
        rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl]
      exact Alike.ok (a := (.normal (.sym r) : Value M)) hR
    | _ => exact .ok hR

/-! ## Strings with unknown parts -/

theorem of_known (hF : F.Knows K) {v : Value M} (hv : K.of v = none) : F.isUnknown v = false := by
  cases v <;> first
    | rfl
    | exact F.isUnknown_sym.2 (hF.known _ hv)

theorem part_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v p : Value M} {n : Nat} (hp : K.part σ v = some (p, n)) :
    ∃ s, F.val p = .str s ∧ Prim.strOfPart τ (F.val v) = some s ∧ Prim.partLength τ (F.val v) ≤ n := by
  unfold Knowledge.part at hp
  split at hp
  · next most hs =>
    cases hp
    have := hF.val_has hs
    revert this; generalize F.val v = w; intro hw
    cases hw with
    | string s hl => exact ⟨s, rfl, rfl, hl⟩
  · cases hp
  · next hn =>
    have hk := of_known hF hn
    cases hs : Prim.strOfPart σ v with
    | none => rw [hs] at hp; cases hp
    | some s =>
      rw [hs] at hp; cases hp
      exact ⟨s, rfl, (strOfPart_eq h hR hk).trans hs, Nat.le_of_eq (partLength_eq h hR hk)⟩

theorem parts_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {vs ps : List (Value M)} {n : Nat}, K.parts σ vs = some (ps, n) →
    ∃ ss, strings (ps.map F.val) = some ss ∧ Prim.strsOfParts τ (vs.map F.val) = some ss ∧ Prim.partsLength τ (vs.map F.val) ≤ n
  | [], _, _, hp => by cases hp; exact ⟨[], rfl, rfl, Nat.le_refl _⟩
  | v :: vs, ps, n, hp => by
    unfold Knowledge.parts at hp
    split at hp
    · next p a qs m h₁ h₂ =>
      cases hp
      obtain ⟨s, hs, ho, hl⟩ := part_sound h hF hR h₁
      obtain ⟨ss, hss, hos, hls⟩ := parts_sound h hF hR h₂
      refine ⟨s :: ss, ?_, ?_, Nat.add_le_add hl hls⟩
      · rw [List.map_cons, hs]; simp only [strings, hss, Option.map_some]
      · simp only [List.map_cons, Prim.strsOfParts, ho, hos]
    · cases hp

/-- spec 025 FR4: a concatenation with unknown parts is the value that stands for it. -/
theorem concat_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) (E' : Env M) :
    Alike F R F.val (K.concat vs σ) (Machine.Prim.stringConcat E' (vs.map F.val) τ) := by
  unfold Knowledge.concat
  split
  · next ps n hp =>
    obtain ⟨ss, hs, ho, hl⟩ := parts_sound h hF hR hp
    split
    · next v hn hv =>
      have made := join_sound hF hv hs
      have few : Prim.tooLong M (Prim.partsLength τ (vs.map F.val)) = none := by
        unfold Prim.tooLong
        rw [Nat.ble_eq] at hn
        rw [show Nat.ble (Prim.partsLength τ (vs.map F.val)) M.limits.stringLength = true by rw [Nat.ble_eq]; exact Nat.le_trans hl hn]
      unfold Machine.Prim.stringConcat
      rw [few, ho]
      show Alike F R F.val (.ok v σ) (.ok (.str (Prim.concatAll 64 ss)) τ)
      rw [← made]; exact .ok hR
    · exact .fail
  · exact .fail

theorem runPrim_alike (h : Fills M F R) (hF : F.Knows K) {p : Notation.Prim} {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (K.runPrim p E x) (Machine.runPrim p (F.env E) y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    simp only [Knowledge.runPrim]
    split
    · exact concat_alike h hF hR vs (F.env E)
    · exact (carried M _).proof h hF hR vs

theorem countsByValue_eq (hF : F.Knows K) (p : Notation.Prim) (vs : List (Value M)) : countsByValue p (vs.map F.val) = countsByValue p vs := by
  have : (vs.map F.val).any isMathematical = vs.any isMathematical := by
    rw [List.any_map]; exact congrArg vs.any (funext fun v => isMathematical_eq hF v)
  simp only [countsByValue, this]

theorem quantities_eq (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true → (vs.map F.val).map asQuantity = (vs.map asQuantity).map F.val
  | [], _ => rfl
  | v :: vs, h => by
    have h := K.clears_cons h
    simp only [List.map_cons, asQuantity_eq hF (of_clear h.1), quantities_eq hF h.2]

theorem runPrimByValue_alike (h : Fills M F R) (hF : F.Knows K) {p : Notation.Prim} {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (K.runPrimByValue p E x) (Machine.runPrimByValue p (F.env E) y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    simp only [Knowledge.runPrimByValue]
    split
    · next hc =>
      have ho : operands p (vs.map F.val) = (operands p vs).map F.val := by
        show (match countsByValue p (vs.map F.val) with | true => (vs.map F.val).map asQuantity | false => vs.map F.val) =
          (match countsByValue p vs with | true => vs.map asQuantity | false => vs).map F.val
        rw [countsByValue_eq hF]
        cases hb : countsByValue p vs with
        | true => rw [hb, Bool.not_true, Bool.or_false] at hc; exact quantities_eq hF hc
        | false => rfl
      show Alike F R F.val _ (Machine.runPrim p (F.env E) (.ok (operands p (vs.map F.val)) τ))
      rw [ho]
      exact runPrim_alike h hF (.ok hR)
    · exact .fail

/-! ## Comparisons of §7.2 -/

theorem typeOf_sound (hF : F.Knows K) {v : Value M} {a : Nat} (h : K.typeOf v = some a) : languageType (F.val v) = some a := by
  unfold Knowledge.typeOf at h
  split at h
  · next hs => cases h; have := hF.val_has hs; revert this; generalize F.val v = w; intro hw; cases hw; rfl
  · next hs => cases h; have := hF.val_has hs; revert this; generalize F.val v = w; intro hw; cases hw; rfl
  · next hn => cases v <;> first | exact h | (rw [hF.sym hn]; exact h)

theorem areOfOneType_iff (v w : Value M) {a b : Nat} (hv : languageType v = some a) (hw : languageType w = some b) : areOfOneType v w = Nat.beq a b := by
  cases v <;> cases hv <;> cases w <;> cases hw <;> rfl

theorem compared_eq (hF : F.Knows K) (how : Sameness) {v w : Value M} (hv : K.clear v = true) (hw : K.clear w = true) :
    Machine.compared how (F.val v) (F.val w) = Machine.compared how v w := by
  have hs := isSame_eq hF v w hv hw
  have hq := fun r (h : K.clear (.sym r : Value M) = true) => hF.sym (hF.clear_sym h)
  cases v <;> cases w <;> first
    | rfl
    | (rw [hq _ hv, hq _ hw] at hs ⊢; cases how <;> first | rfl | exact congrArg (true && ·) hs)
    | (rw [hq _ hv]; rfl)
    | (rw [hq _ hw]; rfl)
    | (cases how <;> first | rfl | exact congrArg (true && ·) hs)

theorem compared_sound (hF : F.Knows K) {how : Sameness} {v w : Value M} {b : Bool} (h : K.compared how v w = .ok b) : Machine.compared how (F.val v) (F.val w) = b := by
  unfold Knowledge.compared at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    cases h; exact compared_eq hF how hc.1 hc.2
  · split at h
    · next a c ha hc =>
      have ht := areOfOneType_iff _ _ (typeOf_sound hF ha) (typeOf_sound hF hc)
      split at h
      · next hn => cases h; simp only [Machine.compared, ht, hn, Bool.false_and]
      · next hy => cases h; simp only [Machine.compared, ht, hy, Bool.and_self]
      · next hy _ => exact comparedUnknown_sound hF (ht.trans hy) h
    · cases h

theorem compareTwo_alike (hF : F.Knows K) (how : Sameness) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (K.compareTwo how x) (compareTwoValues how y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
    · exact .fail
    · exact .fail
    · simp only [List.map_cons, List.map_nil, Knowledge.compareTwo, compareTwoValues]
      split
      · next b hb => rw [compared_sound hF hb]; exact Alike.ok (a := (.bool b : Value M)) hR
      · exact .fail
    · exact .fail

/-! ## Expressions -/

mutual
/-- spec 025 FR2: what an expression gives with unknowns is what it gives with any values in their place. -/
theorem eval_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (e : Exp) {σ τ : M.Store}, R σ τ → Alike F R F.val (K.eval E L e σ) (Machine.eval (F.env E) (F.locals L) e τ)
  | .var i, _, _, hR => by simp only [Knowledge.eval, Machine.eval, F.local?_locals]; exact readLocal_alike hR _
  | .lit l, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact readLiteral_alike h hF hR l
  | .closure a is, σ, _, hR => by
    simp only [Knowledge.eval, Machine.eval, capture_eq, ← F.vals_eq]
    exact Alike.ok (a := (.closure a (capture L is) : Value M)) hR
  | .list es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact makeList_alike h (evalAll_alike h hF es hR)
  | .record s fs es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact makeRecord_alike h hF s fs (evalAll_alike h hF es hR)
  | .field e f, _, _, hR => by
    simp only [Knowledge.eval, Machine.eval]
    have := only_alike (K := K) (eval_alike h hF e hR)
    exact getField_alike h hF f this.1 this.2
  | .index e i, _, _, hR => by
    have he : Alike F R F.val (K.eval E L e _) (Machine.eval (F.env E) (F.locals L) e _) := eval_alike h hF e hR
    simp only [Knowledge.eval, Machine.eval]
    revert he
    generalize K.eval E L e _ = x, Machine.eval (F.env E) (F.locals L) e _ = y
    intro he
    cases he with
    | fail => exact .fail
    | @ok v σ τ hR =>
      simp only [getElement, elements?_eq hF]
      cases elements? v with
      | none => exact .fail
      | some r => exact elementAt_alike h r (eval_alike h hF i hR)
  | .prim p es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact runPrim_alike h hF (evalArgs_alike h hF es hR)
  | .elements e, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact elementsOf_alike h (eval_alike h hF e hR)
  | .childNodes es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact childNodesOf_alike (evalArgs_alike h hF es hR)
  | .asCompletion e, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact toCompletion_alike hF (eval_alike h hF e hR)
  | .same how a b, _, _, hR => by
    simp only [Knowledge.eval, Machine.eval]
    exact compareTwo_alike hF how (andThen_alike (eval_alike h hF a hR) fun hR => andThen_alike (eval_alike h hF b hR) fun hR => Alike.ok (a := []) hR)
  | .byValue p es, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact runPrimByValue_alike h hF (evalArgs_alike h hF es hR)
  | .parse a b, _, _, hR => by
    simp only [Knowledge.eval, Machine.eval]
    exact parseValues_alike h hF (andThen_alike (eval_alike h hF a hR) fun hR => andThen_alike (eval_alike h hF b hR) fun hR => Alike.ok (a := []) hR)
  | .earlyErrors e, _, _, hR => by simp only [Knowledge.eval, Machine.eval]; exact earlyErrorsOf_alike E.prog (eval_alike h hF e hR)
theorem evalAll_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (es : List Exp) {σ τ : M.Store}, R σ τ →
    Alike F R (List.map F.val) (K.evalAll E L es σ) (Machine.evalAll (F.env E) (F.locals L) es τ)
  | [], _, _, hR => by simp only [Knowledge.evalAll, Machine.evalAll]; exact Alike.ok (a := []) hR
  | e :: es, _, _, hR => by
    simp only [Knowledge.evalAll, Machine.evalAll]
    exact andThen_alike (eval_alike h hF e hR) fun hR => evalAll_alike h hF es hR
theorem evalArgs_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (es : List Exp) {σ τ : M.Store}, R σ τ →
    Alike F R (List.map F.val) (K.evalArgs E L es σ) (Machine.evalArgs (F.env E) (F.locals L) es τ)
  | [], _, _, hR => by simp only [Knowledge.evalArgs, Machine.evalArgs]; exact Alike.ok (a := []) hR
  | e :: es, _, _, hR => by
    have rest {σ τ : M.Store} (hR : R σ τ) : Alike F R (List.map F.val) (K.evalArgs E L es σ) (Machine.evalArgs (F.env E) (F.locals L) es τ) := evalArgs_alike h hF es hR
    cases e with
    | var i => simp only [Knowledge.evalArgs, Machine.evalArgs, F.local?_locals]; exact prependTo_alike (rest hR)
    | _ =>
      simp only [Knowledge.evalArgs, Machine.evalArgs]
      exact andThen_alike (eval_alike h hF _ hR) fun hR => rest hR
end

/-! ## Conditions -/

/-- When `f` says something, `g` says the same with the unknowns filled in. -/
def Says {α β : Type} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (to : α → β) (f : α → M.Store → Except Fault Bool) (g : β → M.Store → Except Fault Bool) : Prop :=
  ∀ v {σ τ} {b : Bool}, R σ τ → f v σ = .ok b → g (to v) τ = .ok b

theorem ofExcept_alike (hR : R σ τ) {x y : Except Fault Bool} (h : ∀ b, x = .ok b → y = .ok b) : Alike F R id (Res.ofExcept σ x) (Res.ofExcept τ y) := by
  cases x with
  | ok b => rw [h b rfl]; exact Alike.ok (a := b) hR
  | error e => exact .fail

theorem about_alike {f g : Value M → M.Store → Except Fault Bool} {x y : Res M (Value M)} (h : Alike F R F.val x y) (hf : Says F R F.val f g) :
    Alike F R id (about f x) (about g y) := by
  cases h with
  | ok hR => exact ofExcept_alike hR fun _ hb => hf _ hR hb
  | fail => exact .fail

theorem aboutAll_alike {f g : List (Value M) → M.Store → Except Fault Bool} {x y : Res M (List (Value M))} (h : Alike F R (List.map F.val) x y)
    (hf : Says F R (List.map F.val) f g) : Alike F R id (aboutAll f x) (aboutAll g y) := by
  cases h with
  | ok hR => exact ofExcept_alike hR fun _ hb => hf _ hR hb
  | fail => exact .fail

theorem negate_alike {x y : Res M Bool} (h : Alike F R id x y) : Alike F R id (negate x) (negate y) := by
  cases h with
  | ok hR => rename_i b _ _; exact Alike.ok (a := !b) hR
  | fail => exact .fail

theorem ifTrue_alike {f g : M.Store → Res M Bool} {x y : Res M Bool} (h : Alike F R id x y) (hf : ∀ {σ τ}, R σ τ → Alike F R id (f σ) (g τ)) :
    Alike F R id (ifTrue f x) (ifTrue g y) := by
  cases h with
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact hf hR
    | false => exact Alike.ok (a := false) hR
  | fail => exact .fail

theorem ifFalse_alike {f g : M.Store → Res M Bool} {x y : Res M Bool} (h : Alike F R id x y) (hf : ∀ {σ τ}, R σ τ → Alike F R id (f σ) (g τ)) :
    Alike F R id (ifFalse f x) (ifFalse g y) := by
  cases h with
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact Alike.ok (a := true) hR
    | false => exact hf hR
  | fail => exact .fail

theorem areSame_says (hF : F.Knows K) : Says F R (List.map F.val) K.areSame Machine.areSame := by
  intro vs σ τ b _ hb
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | (cases hb; done)
    | exact congrArg Except.ok (isIt_sound hF (toOption_ok (orRefuse_ok hb)))

theorem firstIsAmong_says (hF : F.Knows K) : Says F R (List.map F.val) K.firstIsAmong Machine.firstIsAmong := by
  intro vs σ τ b _ hb
  cases vs with
  | nil => cases hb
  | cons v vs => exact congrArg Except.ok (isOneOf_sound hF (toOption_ok (orRefuse_ok hb)))

theorem compareOrder_says (hF : F.Knows K) (op : Compare) : Says F R (List.map F.val) (K.compareOrder op) (Machine.compareTwo op) := by
  intro vs σ τ b _ hb
  unfold Knowledge.compareOrder at hb
  cases hc : Machine.compareTwo op vs σ with
  | ok c =>
    rw [hc] at hb; cases hb
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
      | (cases hc; done)
      | exact compareValues_sound hF hc
  | error e =>
    rw [hc] at hb
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
      | (cases hb; done)
      | skip
    simp only at hb
    split at hb
    · next hn =>
      rw [Bool.and_eq_true] at hn
      obtain ⟨x, hv⟩ := isNumber_sound hF hn.1
      obtain ⟨y, hw⟩ := isNumber_sound hF hn.2
      exact isOrdered_sound hF hv hw (toOption_ok (orRefuse_ok hb))
    · cases hb

theorem onePresent_says (hF : F.Knows K) : Says F R (List.map F.val) onePresent onePresent := by
  intro vs σ τ b _ hb
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> first
    | (cases hb; done)
    | exact (congrArg Except.ok (isPresent_eq hF v)).trans hb

theorem hasFieldOf_says (h : Fills M F R) (hF : F.Knows K) (f : Name) : Says F R F.val (hasFieldOf f) (hasFieldOf f) := by
  intro v σ τ b hR hb
  cases v with
  | record r => exact (hasField_eq h hF hR r f).trans hb
  | obj r => exact (hasField_eq h hF hR r f).trans hb
  | completion t v w => exact hb
  | _ => cases hb

theorem hasSlotOf_says (h : Fills M F R) (f : Name) : Says F R F.val (hasSlotOf f) (hasSlotOf f) := by
  intro v σ τ b hR hb
  cases v with
  | obj r =>
    refine Eq.trans ?_ hb
    show Except.ok (isThere (M.field τ (F.addr r) f)) = Except.ok (isThere (M.field σ r f))
    rw [h.field r f hR, isThere_eq]
  | _ => cases hb

theorem isOneOfAlts_says (hF : F.Knows K) (alts : List AltPattern) : Says F R F.val (isOneOfAlts alts) (isOneOfAlts alts) := by
  intro v σ τ b _ hb
  refine Eq.trans ?_ hb
  by_value v hF

theorem listHas_says (h : Fills M F R) (hF : F.Knows K) : Says F R (List.map F.val) K.listHas Machine.listHas := by
  intro vs σ τ b hR hb
  unfold Knowledge.listHas at hb
  split at hb
  · next r v =>
    show Except.ok (isAmong (F.val v) (M.elems τ (F.addr r))) = _
    rw [h.elems r hR, isOneOf_sound hF (toOption_ok (orRefuse_ok hb))]
  · next hn =>
    unfold Machine.listHas at hb
    split at hb
    · next r v => exact absurd rfl (hn r v)
    · next A v =>
      split at hb
      · next s hs =>
        show (match Prim.charSetElement τ (F.val v) with | some s => .ok (A.contains s) | none => badTest : Except Fault Bool) = _
        rw [charSetElement_eq h hR, hs]; exact hb
      · cases hb
    · exact hb
    · exact hb
    · exact hb
    · exact hb
    · cases hb

/-! ### By value -/

theorem firstIsAmongByValue_says (hF : F.Knows K) : Says F R (List.map F.val) K.firstIsAmongByValue Machine.firstIsAmongByValue := by
  intro vs σ τ b _ hb
  cases vs with
  | nil => cases hb
  | cons v vs => exact congrArg Except.ok (Knowledge.amongByValue_sound hF (orRefuse_ok hb))

theorem compareTwoByValue_says (op : Compare) : Says F R (List.map F.val) (Machine.compareTwoByValue op) (Machine.compareTwoByValue op) := by
  intro vs σ τ b _ hb
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩ <;> first
    | (cases hb; done)
    | exact compareByValue_sound hb

/-- A value that isn't in a List is looked for as elsewhere. -/
theorem listHasByValue_other {vs : List (Value M)} (hn : ∀ r v, vs ≠ [.list r, v]) (σ : M.Store) : Machine.listHasByValue vs σ = Machine.listHas vs σ := by
  unfold Machine.listHasByValue
  split
  · exact absurd rfl (hn _ _)
  · rfl

/-- No unknown is a List. -/
theorem list_of_val (hF : F.Knows K) {v : Value M} {r : Ref} (h : F.val v = .list r) : ∃ r', v = .list r' := by
  cases v <;> first
    | exact ⟨_, rfl⟩
    | (cases h; done)
    | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h)

theorem listHasByValue_says (h : Fills M F R) (hF : F.Knows K) : Says F R (List.map F.val) K.listHasByValue Machine.listHasByValue := by
  intro vs σ τ b hR hb
  unfold Knowledge.listHasByValue at hb
  split at hb
  · next r v =>
    show Except.ok (isAmongByValue (F.val v) (M.elems τ (F.addr r))) = _
    rw [h.elems r hR, Knowledge.amongByValue_sound hF (orRefuse_ok hb)]
  · next hn =>
    refine (listHasByValue_other (fun r v e => ?_) τ).trans (listHas_says h hF vs hR hb)
    obtain ⟨w, ws, rfl, hw, e⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨x, xs, rfl, _, e⟩ := List.map_eq_cons_iff.1 e
    obtain rfl := List.map_eq_nil_iff.1 e
    obtain ⟨r', rfl⟩ := list_of_val hF hw
    exact hn r' x rfl

mutual
/-- spec 025 FR2: what is said of a condition with unknowns is so with any values in their place. -/
theorem test_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (c : Test) {σ τ : M.Store}, R σ τ → Alike F R id (K.test E L c σ) (Machine.test (F.env E) (F.locals L) c τ)
  | .is a b, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (areSame_says hF)
  | .isOneOf a bs, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (firstIsAmong_says hF)
  | .isA e t, _, _, hR => by
    simp only [Knowledge.test, Machine.test, isAOf]
    exact about_alike (eval_alike h hF e hR) fun v _ _ _ hR hb => congrArg Except.ok (Knowledge.isA_sound h hF hR (orRefuse_ok hb))
  | .compare op a b, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (compareOrder_says hF op)
  | .not c, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact negate_alike (test_alike h hF c hR)
  | .and cs, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact testAll_alike h hF cs hR
  | .or cs, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact testAny_alike h hF cs hR
  | .implies c d, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact ifFalse_alike (ifTrue_alike (test_alike h hF c hR) fun hR => test_alike h hF d hR) fun hR => Alike.ok (a := true) hR
  | .isPresent e, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalArgs_alike h hF [e] hR) (onePresent_says hF)
  | .hasField e f, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact about_alike (eval_alike h hF e hR) (hasFieldOf_says h hF f)
  | .hasSlot e f, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact about_alike (eval_alike h hF e hR) (hasSlotOf_says h f)
  | .hasInternalMethod e m, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact about_alike (eval_alike h hF e hR) fun v _ _ _ hR hb => (congrArg Except.ok (hasInternalMethod_eq h hF hR m v)).trans hb
  | .contains a b, _, _, hR => by simp only [Knowledge.test, Machine.test, containsOf]; exact aboutAll_alike (evalAll_alike h hF _ hR) (listHas_says h hF)
  | .isInstanceOf e alts, _, _, hR => by simp only [Knowledge.test, Machine.test]; exact about_alike (eval_alike h hF e hR) (isOneOfAlts_says hF alts)
  | .pred p es, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact aboutAll_alike (evalAll_alike h hF es hR) fun vs _ _ _ hR hb => Knowledge.asks_sound h hF hR hb
  | .isByValue a bs, _, _, hR => by
    simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (firstIsAmongByValue_says hF)
  | .isAByValue e t, _, _, hR => by
    simp only [Knowledge.test, Machine.test]
    exact about_alike (eval_alike h hF e hR) fun v _ _ _ hR hb => congrArg Except.ok (Knowledge.isAIn_sound h hF hR (orRefuse_ok hb))
  | .compareByValue op a b, _, _, hR => by
    simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (compareTwoByValue_says op)
  | .containsByValue xs x, _, _, hR => by
    simp only [Knowledge.test, Machine.test]; exact aboutAll_alike (evalAll_alike h hF _ hR) (listHasByValue_says h hF)
theorem testAll_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (cs : List Test) {σ τ : M.Store}, R σ τ →
    Alike F R id (K.testAll E L cs σ) (Machine.testAll (F.env E) (F.locals L) cs τ)
  | [], _, _, hR => by simp only [Knowledge.testAll, Machine.testAll]; exact Alike.ok (a := true) hR
  | c :: cs, _, _, hR => by
    simp only [Knowledge.testAll, Machine.testAll]
    exact ifTrue_alike (test_alike h hF c hR) fun hR => testAll_alike h hF cs hR
theorem testAny_alike (h : Fills M F R) (hF : F.Knows K) : ∀ (cs : List Test) {σ τ : M.Store}, R σ τ →
    Alike F R id (K.testAny E L cs σ) (Machine.testAny (F.env E) (F.locals L) cs τ)
  | [], _, _, hR => by simp only [Knowledge.testAny, Machine.testAny]; exact Alike.ok (a := false) hR
  | c :: cs, _, _, hR => by
    simp only [Knowledge.testAny, Machine.testAny]
    exact ifFalse_alike (test_alike h hF c hR) fun hR => testAny_alike h hF cs hR
end

end Facts
