import Minify.Unknown.Pure

/-!
# What a value is, under other addresses

Whether a value is of a type, a kind or a schema, and what a literal of the standard is, doesn't depend on where the cells are (spec 020 FR2).
-/

namespace Minify

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- By the kind of a value, where a Symbol stays one. -/
macro "by_value" v:ident hF:ident : tactic => `(tactic| (cases $v:ident <;> first | rfl | (rw [Filling.Pure.sym $hF] <;> rfl)))

theorem isThere_eq (v : Value M) : isThere (F.val v) = isThere v := by by_kind v

/-! ## Internal slots and methods -/

theorem methodOf_val (E : Env M) (k m : Name) : F.val (Prim.methodOf E k m) = Prim.methodOf E k m := by
  unfold Prim.methodOf
  split
  · split <;> rfl
  · rfl

theorem internalMethodOf_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (r : Ref) (m : Name) :
    internalMethodOf (F.env E) τ (F.addr r) m = F.val (internalMethodOf E σ r m) := by
  unfold internalMethodOf
  rw [h.field r m hR]
  generalize M.field σ r m = v
  cases v <;> first
    | rfl
    | exact (methodOf_val E _ m).symm
    | (rw [hF.sym]; try exact (hF.sym _).symm)

theorem hasSlot_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (f : Name) (v : Value M) : hasSlot τ f (F.val v) = hasSlot σ f v := by
  cases v with
  | obj r => simp only [Filling.val, hasSlot, h.field r f hR, isThere_eq]
  | sym r => rw [hF.sym] <;> rfl
  | _ => rfl

theorem hasInternalMethod_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (m : Name) (v : Value M) :
    hasInternalMethod (F.env E) τ m (F.val v) = hasInternalMethod E σ m v := by
  cases v with
  | obj r => simp only [Filling.val, hasInternalMethod, internalMethodOf_eq h hF hR, isThere_eq]
  | sym r => rw [hF.sym] <;> rfl
  | _ => rfl

theorem hasMethodOf_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (k m : Name) (r : Ref) :
    hasMethodOf (F.env E) τ k m (F.addr r) = hasMethodOf E σ k m r := by
  unfold hasMethodOf
  rw [internalMethodOf_eq h hF hR]
  generalize internalMethodOf E σ r m = v
  by_value v hF

theorem isExotic_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (k : Name) (v : Value M) : isExotic (F.env E) τ k (F.val v) = isExotic E σ k v := by
  cases v with
  | obj r =>
    simp only [Filling.val, isExotic, hasMethodOf_eq h hF hR, internalMethodOf_eq h hF hR, isThere_eq]
    rfl
  | sym r => rw [hF.sym] <;> rfl
  | _ => rfl

theorem isOrdinary_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (r : Ref) : isOrdinary (F.env E) τ (F.addr r) = isOrdinary E σ r := by
  simp only [isOrdinary, hasMethodOf_eq h hF hR, internalMethodOf_eq h hF hR, isThere_eq]
  rfl

theorem isExtensible_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : isExtensible τ (F.val v) = isExtensible σ v := by
  cases v with
  | obj r =>
    simp only [Filling.val, isExtensible, h.field r _ hR]
    generalize M.field σ r n%"Extensible" = w
    by_value w hF
  | sym r => rw [hF.sym] <;> rfl
  | _ => rfl

theorem isSubschema_env (schema : Name) : ∀ (n : Nat) (k : Name), isSubschema (F.env E) schema n k = isSubschema E schema n k
  | 0, _ => rfl
  | n + 1, k => by
    unfold isSubschema
    simp only [isSubschema_env schema n]
    rfl

theorem isRecordOf_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (s : Name) (v : Value M) : isRecordOf (F.env E) τ s (F.val v) = isRecordOf E σ s v := by
  cases v with
  | record r => simp only [Filling.val, isRecordOf, h.kind r hR, isSubschema_env]
  | sym r => rw [hF.sym] <;> rfl
  | _ => rfl

theorem isKind_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) (k : Kind) : isKind (F.env E) τ (F.val v) k = isKind E σ v k := by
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
        | (rw [hF.sym] <;> rfl)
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

theorem intrinsic_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (x : Name) : Prim.intrinsic (F.env E) x τ = (Prim.intrinsic E x σ).map F.val := by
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
      generalize M.field σ s x = u
      cases u <;> first
        | rfl
        | (rw [hF.sym]; try exact congrArg some (hF.sym _).symm)
    | sym s => rw [hF.sym] <;> rfl
    | _ => rfl
  | sym r => rw [hF.sym] <;> rfl
  | _ => rfl

theorem literal_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (l : Lit) : Prim.literal (F.env E) τ l = (Prim.literal E σ l).map F.val := by
  cases l with
  | number n => cases n with
    | infinity b => cases b <;> rfl
    | _ => rfl
  | infinity b => cases b <;> rfl
  | intrinsic x =>
    simp only [Prim.literal, intrinsic_eq h hF hR]
    cases Prim.intrinsic E x σ <;> rfl
  | symbol x =>
    have there (v : Value M) : (match F.val v with | .absent => .error (.unsupported x) | w => .ok w : Except Fault (Value M)) =
        Except.map F.val (match v with | .absent => .error (.unsupported x) | w => .ok w : Except Fault (Value M)) := by
      cases v <;> first
        | rfl
        | (rw [hF.sym]; exact congrArg Except.ok (hF.sym _).symm)
    have hf : M.field τ (F.env E).agent x = F.val (M.field σ E.agent x) := h.field _ x hR
    simp only [Prim.literal, hf]
    exact there _
  | _ => rfl

/-! ## Values that count by their value -/

theorem isMathematical_eq (hF : F.Pure) (v : Value M) : isMathematical (F.val v) = isMathematical v := by by_value v hF

theorem asQuantity_eq (hF : F.Pure) (v : Value M) : asQuantity (F.val v) = F.val (asQuantity v) := by
  cases v with
  | num x => simp only [Filling.val, asQuantity]; cases extendedValue x <;> rfl
  | sym r => rw [hF.sym]; try exact (hF.sym r).symm
  | _ => rfl

theorem isSameByValue_eq (hF : F.Pure) (v w : Value M) : isSameByValue (F.val v) (F.val w) = isSameByValue v w := by
  have hs := isSame_eq hF v w
  cases v <;> cases w <;> first
    | rfl
    | exact hs
    | (simp only [hF.sym] at hs ⊢; exact hs)

theorem sameIn_eq (hF : F.Pure) (b : Bool) (v w : Value M) : sameIn b (F.val v) (F.val w) = sameIn b v w := by
  cases b
  · exact isSame_eq hF v w
  · exact isSameByValue_eq hF v w

theorem intervalLe_eq (hF : F.Pure) (v w : Value M) : intervalLe (F.val v) (F.val w) = intervalLe v w := by
  cases v <;> first
    | (by_value w hF; done)
    | (rw [hF.sym] <;> rfl)

/-! ## Types -/

theorem fieldsAreIn_cons (b : Bool) (E : Env M) (σ : M.Store) (r : Ref) (f : Name) (fs : List Name) (t : Ty) (ts : List Ty) :
    fieldsAreIn b E σ r (f :: fs) (t :: ts) = (!(M.field σ r f).isAbsent && (isAIn b E σ t (M.field σ r f) && fieldsAreIn b E σ r fs ts)) := by
  rw [fieldsAreIn]
  generalize M.field σ r f = v
  cases v <;> first
    | rfl
    | (simp only [Val.isAbsent, Bool.not_false, Bool.true_and]
       split <;> simp only [*, Bool.true_and, Bool.false_and])

mutual
theorem isAIn_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (b : Bool) : ∀ (t : Ty) (v : Value M), isAIn b (F.env E) τ t (F.val v) = isAIn b E σ t v
  | .any, _ => rfl
  | .undefined, v | .null, v | .boolean, v | .string, v | .symbol, v | .number, v | .bigint, v | .object, v => by by_value v hF
  | .kind k, v => by simp only [isAIn, isKind_eq h hF hR, asQuantity_eq hF]
  | .lit l, v => by
    simp only [isAIn, literal_eq h hF hR]
    cases Prim.literal E σ l with
    | error e => rfl
    | ok w => exact sameIn_eq hF b v w
  | .record s, v => by simp only [isAIn, isRecordOf_eq h hF hR]
  | .recordWith fs ts, v => by
    cases v with
    | record r => exact fieldsAreIn_eq h hF hR b r fs ts
    | sym r => rw [hF.sym] <;> rfl
    | _ => rfl
  | .listOf t, v => by
    cases v with
    | list r =>
      simp only [Filling.val, isAIn, h.elems r hR, List.all_map]
      exact congrArg (List.all _) (funext fun w => isAIn_eq h hF hR b t w)
    | sym r => rw [hF.sym] <;> rfl
    | _ => rfl
  | .nonEmptyListOf t, v => by
    cases v with
    | list r =>
      have each : ((fun w => isAIn b (F.env E) τ t w) ∘ F.val) = fun w => isAIn b E σ t w := funext fun w => isAIn_eq h hF hR b t w
      simp only [Filling.val, isAIn, h.elems r hR]
      cases M.elems σ r with
      | nil => rfl
      | cons w ws =>
        show List.all ((w :: ws).map F.val) _ = List.all (w :: ws) _
        rw [List.all_map, each]
    | sym r => rw [hF.sym] <;> rfl
    | _ => rfl
  | .completion k t, v => by
    cases v with
    | completion c w x => simp only [Filling.val, isAIn, isAIn_eq h hF hR b t w]
    | sym r => rw [hF.sym] <;> rfl
    | _ => rfl
  | .either ts, v => by simp only [isAIn]; exact isAnyOfIn_eq h hF hR b ts v
  | .butNot t u, v => by simp only [isAIn, isAIn_eq h hF hR b t v, isAIn_eq h hF hR b u v]
  | .node nt, v => by by_value v hF
  | .interval t lo hi, v => by
    simp only [isAIn, isAIn_eq h hF hR b t v, literal_eq h hF hR]
    cases Prim.literal E σ lo with
    | error e => rfl
    | ok a => cases Prim.literal E σ hi with
      | error e => rfl
      | ok c => simp only [Except.map, isMathematical_eq hF, asQuantity_eq hF, intervalLe_eq hF]
  | .errorObject _, v => by simp only [isAIn, hasSlot_eq h hF hR]
  | .withSlot f, v => by simp only [isAIn, hasSlot_eq h hF hR]
theorem isAnyOfIn_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (b : Bool) : ∀ (ts : List Ty) (v : Value M),
    isAnyOfIn b (F.env E) τ ts (F.val v) = isAnyOfIn b E σ ts v
  | [], _ => rfl
  | t :: ts, v => by simp only [isAnyOfIn, isAIn_eq h hF hR b t v, isAnyOfIn_eq h hF hR b ts v]
theorem fieldsAreIn_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (b : Bool) (r : Ref) : ∀ (fs : List Name) (ts : List Ty),
    fieldsAreIn b (F.env E) τ (F.addr r) fs ts = fieldsAreIn b E σ r fs ts
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, t :: ts => by
    rw [fieldsAreIn_cons, fieldsAreIn_cons, h.field r f hR, F.isAbsent_val, isAIn_eq h hF hR b t (M.field σ r f), fieldsAreIn_eq h hF hR b r fs ts]
end

end Minify
