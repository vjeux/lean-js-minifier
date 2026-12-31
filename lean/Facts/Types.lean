import Facts.Same

/-!
# What a value is

Whether a value is of a type, a kind or a schema, and what a literal of the standard is, doesn't depend on where the cells are (spec 020 FR2). Of an unknown,
its shape has the answer, or nobody does (spec 025 FR3).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

theorem isThere_eq (v : Value M) : isThere (F.val v) = isThere v := by by_kind v

/-! ## Internal slots and methods -/

theorem methodOf_val (E : Env M) (k m : Name) : F.val (Prim.methodOf E k m) = Prim.methodOf E k m := by
  unfold Prim.methodOf
  split
  · split <;> rfl
  · rfl

theorem internalMethodOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) (m : Name) :
    internalMethodOf (F.env E) τ (F.addr r) m = F.val (internalMethodOf E σ r m) := by
  unfold internalMethodOf
  rw [h.field r m hR]
  generalize M.field σ r m = v
  cases v <;> first
    | rfl
    | exact (methodOf_val E _ m).symm
    | (show _ = F.val (.sym _); rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e])

theorem hasSlot_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (f : Name) (v : Value M) : hasSlot τ f (F.val v) = hasSlot σ f v := by
  cases v with
  | obj r => simp only [Filling.val, hasSlot, h.field r f hR, isThere_eq]
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem hasInternalMethod_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (m : Name) (v : Value M) :
    hasInternalMethod (F.env E) τ m (F.val v) = hasInternalMethod E σ m v := by
  cases v with
  | obj r => simp only [Filling.val, hasInternalMethod, internalMethodOf_eq h hF hR, isThere_eq]
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem hasMethodOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (k m : Name) (r : Ref) :
    hasMethodOf (F.env E) τ k m (F.addr r) = hasMethodOf E σ k m r := by
  unfold hasMethodOf
  rw [internalMethodOf_eq h hF hR]
  generalize internalMethodOf E σ r m = v
  by_value v hF

theorem isExotic_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (k : Name) (v : Value M) : isExotic (F.env E) τ k (F.val v) = isExotic E σ k v := by
  cases v with
  | obj r =>
    simp only [Filling.val, isExotic, hasMethodOf_eq h hF hR, internalMethodOf_eq h hF hR, isThere_eq]
    rfl
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem isOrdinary_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : isOrdinary (F.env E) τ (F.addr r) = isOrdinary E σ r := by
  simp only [isOrdinary, hasMethodOf_eq h hF hR, internalMethodOf_eq h hF hR, isThere_eq]
  rfl

theorem isExtensible_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (v : Value M) : isExtensible τ (F.val v) = isExtensible σ v := by
  cases v with
  | obj r =>
    simp only [Filling.val, isExtensible, h.field r _ hR]
    generalize M.field σ r n%"Extensible" = w
    by_value w hF
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem isSubschema_env (schema : Name) : ∀ (n : Nat) (k : Name), isSubschema (F.env E) schema n k = isSubschema E schema n k
  | 0, _ => rfl
  | n + 1, k => by
    unfold isSubschema
    simp only [isSubschema_env schema n]
    rfl

theorem isRecordOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (s : Name) (v : Value M) : isRecordOf (F.env E) τ s (F.val v) = isRecordOf E σ s v := by
  cases v with
  | record r => simp only [Filling.val, isRecordOf, h.kind r hR, isSubschema_env]
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

/-- A value that is no unknown is of the same kinds. -/
theorem isKind_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v : Value M} (hv : K.of v = none) (k : Kind) : isKind (F.env E) τ (F.val v) k = isKind E σ v k := by
  have hs : ∀ r, v = .sym r → F.val v = .sym (F.addr r) := by rintro r rfl; exact hF.sym hv
  cases k <;> simp only [isKind] <;> first
    | exact F.isLanguageValue_eq v
    | exact isRecordOf_eq h hF hR _ v
    | exact hasInternalMethod_eq h hF hR _ v
    | exact hasSlot_eq h hF hR _ v
    | exact isExotic_eq h hF hR _ v
    | exact isExtensible_eq h hF hR v
    | (rw [isExotic_eq h hF hR, hasInternalMethod_eq h hF hR]; done)
    | (cases v <;> first
        | rfl
        | (rw [hs _ rfl] <;> rfl)
        | (rename_i t n; cases n <;> rfl)
        | (simp only [Filling.val, isOrdinary_eq h hF hR, hasMethodOf_eq h hF hR]; done)
        | (rename_i r
           simp only [Filling.val, isOrdinary_eq h hF hR]
           rw [show isExtensible τ (.obj (F.addr r)) = isExtensible σ (.obj r) from isExtensible_eq h hF hR (.obj r)]))

/-! ## Literals -/

theorem realmOf_eq (h : Fills M F R) (hR : R σ τ) : Prim.realmOf (F.env E) τ = F.val (Prim.realmOf E σ) := by
  obtain ⟨P, callers, cx, ag⟩ := E
  cases cx with
  | nil => rfl
  | cons c cs => exact h.field c _ hR

/-- What is there, as a result. -/
theorem there_eq {α : Type} (hF : F.Knows K) (none : α) (some : Value M → α) (v : Value M) :
    (match F.val v with | .absent => none | w => some w) = match v with | .absent => none | w => some (F.val w) := by
  cases v <;> first
    | rfl
    | (show _ = some (F.val (.sym _)); rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e])

theorem intrinsic_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (x : Name) : Prim.intrinsic (F.env E) x τ = (Prim.intrinsic E x σ).map F.val := by
  unfold Prim.intrinsic
  rw [realmOf_eq h hR]
  generalize Prim.realmOf E σ = v
  cases v with
  | record r =>
    simp only [Filling.val, h.field r _ hR]
    generalize M.field σ r n%"Intrinsics" = w
    cases w with
    | record s =>
      simp only [Filling.val, h.field s _ hR]
      refine (there_eq hF none some _).trans ?_
      cases M.field σ s x <;> rfl
    | sym s => rcases hF.cases s with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
    | _ => rfl
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem literal_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (l : Lit) : Prim.literal (F.env E) τ l = (Prim.literal E σ l).map F.val := by
  cases l with
  | number n => cases n with
    | infinity b => cases b <;> rfl
    | _ => rfl
  | infinity b => cases b <;> rfl
  | intrinsic x =>
    simp only [Prim.literal, intrinsic_eq h hF hR]
    cases Prim.intrinsic E x σ <;> rfl
  | symbol x =>
    have hf : M.field τ (F.env E).agent x = F.val (M.field σ E.agent x) := h.field _ x hR
    simp only [Prim.literal, hf]
    refine (there_eq (α := Except Fault (Value M)) hF (.error (.unsupported x)) .ok _).trans ?_
    cases M.field σ E.agent x <;> rfl
  | _ => rfl

/-! ## Values that count by their value -/

theorem isMathematical_eq (hF : F.Knows K) (v : Value M) : isMathematical (F.val v) = isMathematical v := by by_value v hF

theorem asQuantity_eq (hF : F.Knows K) {v : Value M} (hv : K.of v = none) : asQuantity (F.val v) = F.val (asQuantity v) := by
  cases v with
  | num x => simp only [Filling.val, asQuantity]; cases extendedValue x <;> rfl
  | sym r => rw [show asQuantity (.sym r : Value M) = .sym r from rfl, hF.sym hv]; rfl
  | _ => rfl

theorem of_quantity {v : Value M} (hv : K.of v = none) : K.of (asQuantity v) = none := by
  cases v with
  | num x => simp only [asQuantity]; cases extendedValue x <;> rfl
  | sym r => exact hv
  | _ => rfl

theorem of_clear {v : Value M} (hv : K.clear v = true) : K.of v = none := by
  cases v <;> first
    | rfl
    | exact Option.isNone_iff_eq_none.1 hv

theorem isSameByValue_eq (hF : F.Knows K) (v w : Value M) (hv : K.clear v = true) (hw : K.clear w = true) : isSameByValue (F.val v) (F.val w) = isSameByValue v w := by
  have hs := isSame_eq hF v w hv hw
  have hq := fun r (h : K.clear (.sym r : Value M) = true) => hF.sym (hF.clear_sym h)
  cases v <;> cases w <;> first
    | rfl
    | exact hs
    | (rw [hq _ hv, hq _ hw] at hs ⊢; exact hs)
    | (rw [hq _ hv] at hs ⊢; exact hs)
    | (rw [hq _ hw] at hs ⊢; exact hs)

theorem sameIn_eq (hF : F.Knows K) (b : Bool) (v w : Value M) (hv : K.clear v = true) (hw : K.clear w = true) : sameIn b (F.val v) (F.val w) = sameIn b v w := by
  cases b
  · exact isSame_eq hF v w hv hw
  · exact isSameByValue_eq hF v w hv hw

theorem intervalLe_eq (hF : F.Knows K) {v w : Value M} (hv : K.of v = none) (hw : K.of w = none) : intervalLe (F.val v) (F.val w) = intervalLe v w := by
  cases v <;> first
    | (rw [hF.sym hv] <;> rfl)
    | (cases w <;> first
        | rfl
        | (rw [hF.sym hw] <;> rfl))

/-! ## Types -/

/-- "`a` and `b`", when both have an answer. -/
def both (f : Bool → Bool → Bool) : Option Bool → Option Bool → Option Bool
  | some a, some b => some (f a b)
  | _, _ => none

theorem both_some {f : Bool → Bool → Bool} {a b : Option Bool} {c : Bool} (h : both f a b = some c) : ∃ x y, a = some x ∧ b = some y ∧ c = f x y := by
  cases a <;> cases b <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- Whether something holds of each value, when that has an answer for each up to the first of which it doesn't hold. -/
def everyOne {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a :: as => match f a with
    | some true => everyOne f as
    | r => r

theorem everyOne_some {α β : Type} {f : α → Option Bool} {g : β → Bool} {to : α → β} (hf : ∀ a b, f a = some b → g (to a) = b) : ∀ {as : List α} {b : Bool},
    everyOne f as = some b → (as.map to).all g = b
  | [], _, h => by cases h; rfl
  | a :: as, b, h => by
    unfold everyOne at h
    split at h
    · next ha => simp only [List.map_cons, List.all_cons, hf _ _ ha, everyOne_some hf h, Bool.true_and]
    · next hn =>
      cases b with
      | true => exact absurd h (hn · )
      | false => simp only [List.map_cons, List.all_cons, hf _ _ h, Bool.false_and]

mutual
/-- Whether a value is of a type, when that is so whatever the unknowns are. -/
def Knowledge.isA (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) : Ty → Value M → Option Bool
  | .lit l, v => match Prim.literal E σ l with
    | .ok w => K.same v w
    | .error _ => some false
  | .recordWith fs ts, v => match v with
    | .record r => K.fieldsAre E σ r fs ts
    | _ => some false
  | .listOf t, v => match v with
    | .list r => everyOne (fun w => K.isA E σ t w) (M.elems σ r)
    | _ => some false
  | .nonEmptyListOf t, v => match v with
    | .list r => match M.elems σ r with
      | [] => some false
      | ws => everyOne (fun w => K.isA E σ t w) ws
    | _ => some false
  | .completion k t, v => match v with
    | .completion c w _ => match isCompletionKind c k with
      | true => K.isA E σ t w
      | false => some false
    | _ => some false
  | .either ts, v => K.isAnyOf E σ ts v
  | .butNot t u, v => both (fun a b => a && !b) (K.isA E σ t v) (K.isA E σ u v)
  | .interval t lo hi, v => match K.of v, Prim.literal E σ lo, Prim.literal E σ hi with
    | none, .ok a, .ok b => match (K.of a).isNone && (K.of b).isNone with
      | true => both (· && ·) (K.isA E σ t v) (some (intervalLe a v && intervalLe v b))
      | false => none
    | none, _, _ => both (· && ·) (K.isA E σ t v) (some false)
    | some _, _, _ => none
  | .any, _ => some true
  | .undefined, v => K.byShape .undefined v (isAIn false E σ .undefined v)
  | .null, v => K.byShape .null v (isAIn false E σ .null v)
  | .boolean, v => K.byShape .boolean v (isAIn false E σ .boolean v)
  | .string, v => K.byShape .string v (isAIn false E σ .string v)
  | .symbol, v => K.byShape .symbol v (isAIn false E σ .symbol v)
  | .number, v => K.byShape .number v (isAIn false E σ .number v)
  | .bigint, v => K.byShape .bigint v (isAIn false E σ .bigint v)
  | .object, v => K.byShape .object v (isAIn false E σ .object v)
  | .kind k, v => K.byShape (.kind k) v (isKind E σ v k)
  | .record s, v => K.byShape (.record s) v (isRecordOf E σ s v)
  | .node nt, v => K.byShape (.node nt) v (isAIn false E σ (.node nt) v)
  | .errorObject t, v => K.byShape (.errorObject t) v (hasSlot σ n%"ErrorData" v)
  | .withSlot f, v => K.byShape (.withSlot f) v (hasSlot σ f v)
/-- The same for one of some types. -/
def Knowledge.isAnyOf (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) : List Ty → Value M → Option Bool
  | [], _ => some false
  | t :: ts, v => match K.isA E σ t v with
    | some false => K.isAnyOf E σ ts v
    | r => r
/-- The same for the fields of a Record. -/
def Knowledge.fieldsAre (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (r : Ref) : List Name → List Ty → Option Bool
  | f :: fs, t :: ts => match (M.field σ r f).isAbsent, K.isA E σ t (M.field σ r f) with
    | true, _ => some false
    | false, some true => K.fieldsAre E σ r fs ts
    | false, r => r
  | [], [] => some true
  | _, _ => some false
/-- What the shape of an unknown says of a type, and of another value what is so. -/
def Knowledge.byShape (K : Knowledge M.toSorts) (t : Ty) (v : Value M) (known : Bool) : Option Bool :=
  match K.of v with
  | some s => s.isA t
  | none => some known
end

theorem byShape_sound (hF : F.Knows K) {t : Ty} {v : Value M} {known b : Bool} (h : K.byShape t v known = some b)
    (hk : K.of v = none → isAIn false (F.env E) τ t (F.val v) = known) : isAIn false (F.env E) τ t (F.val v) = b := by
  unfold Knowledge.byShape at h
  split at h
  · next s hs => exact Shape.isA_sound (hF.val_has hs) _ _ h
  · next hn => cases h; exact hk hn

/-- A type of the language, of a value that is no unknown. -/
theorem of_language (hF : F.Knows K) {v : Value M} (hv : K.of v = none) (t : Ty) (ht : ∀ r, isAIn false (F.env E) τ t (.sym (F.addr r)) = isAIn false E σ t (.sym r))
    (other : (∀ r, v ≠ .sym r) → isAIn false (F.env E) τ t (F.val v) = isAIn false E σ t v) : isAIn false (F.env E) τ t (F.val v) = isAIn false E σ t v := by
  by_cases hs : ∃ r, v = .sym r
  · obtain ⟨r, rfl⟩ := hs; rw [hF.sym hv]; exact ht r
  · exact other fun r e => hs ⟨r, e⟩

mutual
/-- spec 025 FR2: what `Knowledge.isA` says is so, whatever the unknowns are and wherever the cells are. -/
theorem Knowledge.isA_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {t : Ty} {v : Value M} {b : Bool}, K.isA E σ t v = some b →
    isAIn false (F.env E) τ t (F.val v) = b
  | .any, _, _, hb => by simp only [Knowledge.isA] at hb; cases hb; rfl
  | .undefined, v, _, hb | .null, v, _, hb | .boolean, v, _, hb | .string, v, _, hb | .symbol, v, _, hb | .number, v, _, hb | .bigint, v, _, hb
  | .object, v, _, hb | .node _, v, _, hb => by
    simp only [Knowledge.isA] at hb
    exact byShape_sound hF hb fun hv => of_language hF hv _ (fun _ => rfl) fun hs => by cases v <;> first | rfl | exact absurd rfl (hs _)
  | .kind k, v, _, hb => by
    simp only [Knowledge.isA] at hb
    exact byShape_sound hF hb fun hv => by simp only [isAIn, Bool.false_and]; exact isKind_eq h hF hR hv k
  | .record s, v, _, hb => by
    simp only [Knowledge.isA] at hb
    exact byShape_sound hF hb fun hv => isRecordOf_eq h hF hR s v
  | .errorObject _, v, _, hb | .withSlot _, v, _, hb => by
    simp only [Knowledge.isA] at hb
    exact byShape_sound hF hb fun hv => hasSlot_eq h hF hR _ v
  | .lit l, v, b, hb => by
    simp only [Knowledge.isA] at hb
    simp only [isAIn, literal_eq h hF hR]
    split at hb
    · next w hw => rw [hw]; exact Knowledge.same_sound hF hb
    · next hw => rw [hw]; cases hb; rfl
  | .recordWith fs ts, v, b, hb => by
    simp only [Knowledge.isA] at hb
    split at hb
    · next r => exact Knowledge.fieldsAre_sound h hF hR r hb
    · next hv =>
      cases hb
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)
  | .listOf t, v, b, hb => by
    simp only [Knowledge.isA] at hb
    split at hb
    · next r =>
      simp only [Filling.val, isAIn, h.elems r hR]
      exact everyOne_some (g := fun w => isAIn false (F.env E) τ t w) (fun w b hw => Knowledge.isA_sound h hF hR hw) hb
    · next hv =>
      cases hb
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)
  | .nonEmptyListOf t, v, b, hb => by
    simp only [Knowledge.isA] at hb
    split at hb
    · next r =>
      simp only [Filling.val, isAIn, h.elems r hR]
      split at hb
      · next he => cases hb; rw [he]; rfl
      · next ws he =>
        have := everyOne_some (g := fun w => isAIn false (F.env E) τ t w) (to := F.val) (fun w b hw => Knowledge.isA_sound h hF hR hw) hb
        revert this he
        cases M.elems σ r with
        | nil => intro he; exact absurd rfl he
        | cons w ws => intro _ this; exact this
    · next hv =>
      cases hb
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)
  | .completion k t, v, b, hb => by
    simp only [Knowledge.isA] at hb
    split at hb
    · next c w x =>
      simp only [Filling.val, isAIn]
      split at hb
      · next hc => rw [hc, Bool.true_and]; exact Knowledge.isA_sound h hF hR hb
      · next hc => cases hb; rw [hc, Bool.false_and]
    · next hv =>
      cases hb
      cases v <;> first
        | exact absurd rfl (hv _ _ _)
        | rfl
        | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)
  | .either ts, v, b, hb => by simp only [Knowledge.isA] at hb; simp only [isAIn]; exact Knowledge.isAnyOf_sound h hF hR hb
  | .butNot t u, v, b, hb => by
    simp only [Knowledge.isA] at hb
    obtain ⟨x, y, hx, hy, rfl⟩ := both_some hb
    simp only [isAIn, Knowledge.isA_sound h hF hR hx, Knowledge.isA_sound h hF hR hy]
  | .interval t lo hi, v, b, hb => by
    simp only [Knowledge.isA] at hb
    simp only [isAIn, literal_eq h hF hR]
    split at hb
    · next a c hv ha hc =>
      rw [ha, hc]
      split at hb
      · next hn =>
        rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at hn
        obtain ⟨x, y, hx, hy, rfl⟩ := both_some hb
        cases hy
        simp only [Except.map, Bool.false_and, Knowledge.isA_sound h hF hR hx, intervalLe_eq hF hn.1 hv, intervalLe_eq hF hv hn.2]
      · cases hb
    · next hn _ hne =>
      obtain ⟨x, y, hx, hy, rfl⟩ := both_some hb
      cases hy
      rw [Knowledge.isA_sound h hF hR hx]
      refine congrArg (x && ·) ?_
      cases ha : Prim.literal E σ lo with
      | error => rfl
      | ok a => cases hc : Prim.literal E σ hi with
        | error => rfl
        | ok c => exact absurd hc (hne a c ha)
    · cases hb
theorem Knowledge.isAnyOf_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ {ts : List Ty} {v : Value M} {b : Bool}, K.isAnyOf E σ ts v = some b →
    isAnyOfIn false (F.env E) τ ts (F.val v) = b
  | [], _, _, hb => by simp only [Knowledge.isAnyOf] at hb; cases hb; rfl
  | t :: ts, v, b, hb => by
    simp only [Knowledge.isAnyOf] at hb
    simp only [isAnyOfIn]
    split at hb
    · next ht => rw [Knowledge.isA_sound h hF hR ht]; exact Knowledge.isAnyOf_sound h hF hR hb
    · next hn =>
      cases b with
      | true => rw [Knowledge.isA_sound h hF hR hb]
      | false => exact absurd hb hn
theorem Knowledge.fieldsAre_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : ∀ {fs : List Name} {ts : List Ty} {b : Bool},
    K.fieldsAre E σ r fs ts = some b → fieldsAreIn false (F.env E) τ (F.addr r) fs ts = b
  | [], [], _, hb => by simp only [Knowledge.fieldsAre] at hb; cases hb; rfl
  | [], _ :: _, _, hb => by simp only [Knowledge.fieldsAre] at hb; cases hb; rfl
  | _ :: _, [], _, hb => by simp only [Knowledge.fieldsAre] at hb; cases hb; rfl
  | f :: fs, t :: ts, b, hb => by
    have cons (E : Env M) (σ : M.Store) (r : Ref) : fieldsAreIn false E σ r (f :: fs) (t :: ts) =
        (!(M.field σ r f).isAbsent && (isAIn false E σ t (M.field σ r f) && fieldsAreIn false E σ r fs ts)) := by
      rw [fieldsAreIn]
      generalize M.field σ r f = v
      cases v <;> first
        | rfl
        | (simp only [Val.isAbsent, Bool.not_false, Bool.true_and]
           split <;> simp only [*, Bool.true_and, Bool.false_and])
    simp only [Knowledge.fieldsAre] at hb
    rw [cons, h.field r f hR, F.isAbsent_val]
    split at hb
    · next ha => cases hb; rw [ha]; rfl
    · next ha ht => rw [ha, Knowledge.isA_sound h hF hR ht, Knowledge.fieldsAre_sound h hF hR r hb]; rfl
    · next ha hn =>
      cases b with
      | true => exact absurd hb hn
      | false => rw [ha, Knowledge.isA_sound h hF hR hb]; rfl
end

end Facts
