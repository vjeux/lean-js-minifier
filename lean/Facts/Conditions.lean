import Facts.Types

/-!
# Conditions

What a condition of the machine is made of: comparisons, and the predicates of the text (`Ecma.Notation.Pred`). `Knowledge.asks` answers a predicate as the machine does,
when no unknown is in its arguments, or in what it looks at besides them; otherwise it refuses (spec 025 FR2).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- What somebody who runs with unknowns says when nothing is known. -/
def orRefuse {α : Type} : Option α → Except Fault α
  | some a => .ok a
  | none => .error unknownFault

theorem orRefuse_ok {α : Type} {o : Option α} {a : α} (h : orRefuse o = .ok a) : o = some a := by cases o <;> cases h; rfl

theorem isPresent_eq (hF : F.Knows K) (v : Value M) : isPresent (F.val v) = isPresent v := by by_value v hF

/-! ## Comparisons -/

/-- An order that was found is the order of the values, since no unknown has one. -/
theorem compareValues_sound (hF : F.Knows K) {op : Compare} {v w : Value M} {b : Bool} (hb : compareValues op v w = .ok b) :
    compareValues op (F.val v) (F.val w) = .ok b := by
  cases v with
  | math a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | real a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | _ => cases w <;> first | exact hb | (cases hb; done)

/-- The same, where a Number beside a mathematical value counts by its value. -/
theorem compareByValue_sound {op : Compare} {v w : Value M} {b : Bool} (hb : compareByValue op v w = .ok b) :
    compareByValue op (F.val v) (F.val w) = .ok b := by
  cases v with
  | math a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | real a => cases a <;> cases w <;> first | exact hb | (cases hb; done)
  | _ => cases w <;> first | exact hb | (cases hb; done)

/-! ## The same answer -/

/-- When the first gives an answer, the second gives the same one. -/
def SameAnswer (x y : Except Fault Bool) : Prop := ∀ b, x = .ok b → y = .ok b

theorem SameAnswer.of_eq {x y : Except Fault Bool} (h : y = x) : SameAnswer x y := fun _ hb => h.trans hb

/-- `cases` on what the first side looks at in the arguments, up to `n` values one after the other. What is left are the arguments for which it has an answer
that comes from the store, from an address or from the calls. -/
macro "by_arguments" n:num : tactic => `(tactic| (
  show SameAnswer _ _
  peel $n
  all_goals try first
    | exact fun _ h => h
    | (intro _ h; cases h; done)))
/-- The same for all that it looks at. -/
macro "by_arguments" : tactic => `(tactic| by_arguments 12)

/-! ## Questions about bindings, properties and fields -/

theorem bindingIs_same (h : Fills M F R) (hR : R σ τ) {f : Binding M.toSorts → Bool} (hf : ∀ b, f (F.binding b) = f b) (vs : List (Value M)) :
    SameAnswer (bindingIs f vs σ) (bindingIs f (vs.map F.val) τ) := by
  have there (env : Ref) (n : M.Str) : SameAnswer (match M.binding σ env n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding"))
      (match M.binding τ (F.addr env) n with | some b => .ok (f b) | none => .error (.stuck n%"no such binding")) := by
    rw [h.binding env n hR]
    cases M.binding σ env n with
    | none => exact fun _ h => h
    | some b => exact .of_eq (congrArg Except.ok (hf b))
  by_arguments
  all_goals exact there _ _

theorem propertyIs_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {f : Property M.toSorts → Bool} (hf : ∀ p, f (F.property p) = f p) {vs : List (Value M)}
    (hc : K.clears vs = true) : SameAnswer (propertyIs f vs σ) (propertyIs f (vs.map F.val) τ) := by
  by_arguments 3
  next o k =>
  show SameAnswer _ (match Prim.propertyOf τ (F.addr o) (F.val k) with | some p => .ok (f p) | none => .error (.stuck n%"no such property"))
  rw [propertyOf_eq h hF hR o (show K.clear k = true from (K.clears_cons hc).1)]
  show SameAnswer (match Prim.propertyOf σ o k with | some p => .ok (f p) | none => .error (.stuck n%"no such property")) _
  cases Prim.propertyOf σ o k with
  | none => exact fun _ h => h
  | some p => exact .of_eq (congrArg Except.ok (hf p))

theorem allFieldsOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : Prim.allFieldsOf τ (F.addr r) = (Prim.allFieldsOf σ r).map F.fields := by
  unfold Prim.allFieldsOf
  rw [h.field r _ hR, h.fields r hR]
  generalize M.field σ r Prim.askedBy = v
  by_value v hF

theorem hasField_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) (f : Name) : Prim.hasField τ (F.addr r) f = Prim.hasField σ r f := by
  unfold Prim.hasField
  rw [h.field r f hR, h.field r Prim.askedBy hR]
  generalize M.field σ r f = v
  cases v <;> first
    | rfl
    | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)
    | skip
  generalize M.field σ r Prim.askedBy = w
  by_value w hF

theorem isFullyPopulated_eq (h : Fills M F R) (hR : R σ τ) (d : Ref) : isFullyPopulated τ (F.addr d) = isFullyPopulated σ d := by
  simp only [isFullyPopulated, h.field d _ hR, isThere_eq]

theorem allConfigurable_eq (h : Fills M F R) (hR : R σ τ) (o : Ref) : ∀ ks : List (Key M.toSorts), allConfigurable τ (F.addr o) (ks.map F.key) = allConfigurable σ o ks
  | [] => rfl
  | k :: ks => by
    simp only [List.map_cons, allConfigurable, h.prop o k hR]
    cases M.prop σ o k with
    | none => rfl
    | some p => simp only [Option.map_some, allConfigurable_eq h hR o ks]; cases p <;> rfl

theorem fieldName_eq (hF : F.Knows K) {n : Value M} (hn : K.clear n = true) : Prim.fieldName (F.val n) = Prim.fieldName n := by
  cases n with
  | sym r => rw [hF.sym (hF.clear_sym hn)]; rfl
  | _ => rfl

/-- Whether the implementation has a field that isn't in the Record itself (`Prim.askedBy`). -/
theorem hasAskedField_same (h : Fills M F R) (hR : R σ τ) (record f : Name) : SameAnswer (Prim.hasAskedField record f σ) (Prim.hasAskedField record f τ) := by
  have ha : AnswerFilled F R (M.implementation record [.enum f] σ) (M.implementation record [.enum f] τ) :=
    h.implementation record [.enum f] hR fun v hv => by rw [List.mem_singleton.1 hv]; rfl
  unfold Prim.hasAskedField
  revert ha
  generalize M.implementation record [.enum f] σ = x, M.implementation record [.enum f] τ = y
  intro ha
  cases ha with
  | none | error => exact fun _ h => h
  | @ok v => cases v with
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [e]
      cases w <;> first
        | (cases hw; done)
        | exact fun _ h => h
    | _ => exact fun _ h => h

theorem hasFieldNamed_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) {n : Value M} (hn : K.clear n = true) :
    SameAnswer (Prim.hasFieldNamed σ r n) (Prim.hasFieldNamed τ (F.addr r) (F.val n)) := by
  unfold Prim.hasFieldNamed
  rw [fieldName_eq hF hn]
  cases Prim.fieldName n with
  | none => exact fun _ h => h
  | some f =>
    simp only [h.field r _ hR]
    generalize M.field σ r f = v, M.field σ r Prim.askedBy = w
    cases v with
    | absent => cases w with
      | enum record => exact hasAskedField_same h hR record f
      | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact fun _ h => h
      | _ => exact fun _ h => h
    | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact fun _ h => h
    | _ => exact fun _ h => h

/-- What a function object is known by. -/
theorem algorithmOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (f : Ref) : Prim.algorithmOf τ (F.addr f) = Prim.algorithmOf σ f := by
  unfold Prim.algorithmOf
  rw [h.field f _ hR, h.field f _ hR]
  generalize M.field σ f n%"Behaviour" = v, M.field σ f n%"Call" = w
  cases v <;> first
    | rfl
    | (by_value w hF; done)
    | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> by_value w hF)

/-! ## Questions about Parse Nodes and texts -/

theorem names_eq : ∀ vs : List (Value M), Prim.names (vs.map F.val) = Prim.names vs
  | [] => rfl
  | v :: vs => by
    cases v with
    | enum x => simp only [List.map_cons, Filling.val, Prim.names, names_eq vs]
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [List.map_cons, e]
      cases w <;> first
        | (cases hw; done)
        | rfl
    | _ => rfl

theorem hasUseStrict_eq (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) : hasUseStrict τ (F.addr t) n = hasUseStrict σ t n := by
  unfold hasUseStrict
  rw [h.field t _ hR]
  exact text_val _ _ _

theorem aroundIs_eq (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) (f : List ParseNode → Bool) : aroundIs τ (F.addr t) n f = aroundIs σ t n f := by
  unfold aroundIs
  rw [around_eq h hR]

theorem aroundIsAny_eq (h : Fills M F R) (hR : R σ τ) (t : Ref) (n : ParseNode) (r : Ref) (f : List Name → List ParseNode → Bool) :
    aroundIsAny τ (F.addr t) n (F.addr r) f = aroundIsAny σ t n r f := by
  simp only [aroundIsAny, h.elems r hR, names_eq, aroundIs_eq h hR]

/-- What has code points in it is no unknown. -/
theorem codePointsVal_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {cs : List Nat} (hv : Prim.codePointsVal σ v = some cs) :
    Prim.codePointsVal τ (F.val v) = some cs := by
  cases v <;> first
    | (cases hv; done)
    | exact (codePointsVal_eq h hR rfl).trans hv

theorem characterNumbers_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {cs : List Nat} (hv : Prim.characterNumbers σ v = some cs) :
    Prim.characterNumbers τ (F.val v) = some cs := by
  cases v <;> first
    | (cases hv; done)
    | exact (characterNumbers_eq h hR rfl).trans hv

theorem codePointsIn_sound (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)} {cs : List Nat}, codePointsIn σ vs = some cs → codePointsIn τ (vs.map F.val) = some cs
  | [], _, hv => hv
  | v :: vs, cs, hv => by
    unfold codePointsIn at hv
    split at hv
    · next ha hb => simp only [List.map_cons, codePointsIn, characterNumbers_sound h hR ha, codePointsIn_sound h hR hb]; exact hv
    · cases hv

theorem canonicalValue_eq (h : Fills M F R) (hR : R σ τ) {p v : Value M} (hp : F.isUnknown p = false) (hv : F.isUnknown v = false) :
    Prim.canonicalValue τ (F.val p) (F.val v) = Prim.canonicalValue σ p v := by
  simp only [Prim.canonicalValue, Prim.nameOf, codePointsVal_eq h hR hp, codePointsVal_eq h hR hv]

/-- A Boolean, if a value is one. -/
def bool? : Value M → Option Bool
  | .bool b => some b
  | _ => none

theorem bool?_eq (hF : F.Knows K) (v : Value M) : bool? (F.val v) = bool? v := by by_value v hF

theorem flagsOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (r : Ref) : Prim.flagsOf τ (F.addr r) = Prim.flagsOf σ r := by
  have of (σ : M.Store) (r : Ref) : Prim.flagsOf σ r =
      match bool? (M.field σ r n%"Unicode"), bool? (M.field σ r n%"UnicodeSets"), bool? (M.field σ r n%"IgnoreCase") with
      | some u, some v, some i => some (u || v, i)
      | _, _, _ => none := by
    unfold Prim.flagsOf
    generalize M.field σ r n%"Unicode" = a, M.field σ r n%"UnicodeSets" = b, M.field σ r n%"IgnoreCase" = c
    cases a <;> try rfl
    cases b <;> try rfl
    cases c <;> rfl
  simp only [of, h.field r _ hR, bool?_eq hF]

/-! ## Questions about the calls -/

theorem isRunning_eq (a : AlgId) : ∀ fs : List (Frame M.toSorts), isRunning a (fs.map F.frame) = isRunning a fs
  | [] => rfl
  | .resumed c d :: fs => isRunning_eq a fs
  | .alg id pc L d :: fs => by simp only [List.map_cons, Filling.frame, isRunning, isRunning_eq a fs]

theorem isSortingTypedArray_eq : ∀ fs : List (Frame M.toSorts), isSortingTypedArray (fs.map F.frame) = isSortingTypedArray fs
  | [] => rfl
  | f :: fs => by
    have ih := isSortingTypedArray_eq fs
    simp only [List.map_cons, isSortingTypedArray, ih]
    cases f with
    | resumed c d => rfl
    | alg id pc L d => cases fs with
      | nil => rfl
      | cons g gs => cases g <;> rfl

theorem says_eq (hF : F.Knows K) (P : Machine.Program) (a x : Name) (name : Option Name) (f : Frame M.toSorts) : says P a x name (F.frame f) = says P a x name f := by
  unfold says
  rw [aliasOf_frame]
  cases f with
  | resumed c d => rfl
  | alg id pc L d =>
    simp only [Filling.frame]
    generalize aliasOf P x (.alg id pc L d) = v
    cases Nat.beq id a with
    | false => rfl
    | true => by_value v hF

theorem isDirectEval_eq (hF : F.Knows K) (P : Machine.Program) (fs : List (Frame M.toSorts)) : isDirectEval P (fs.map F.frame) = isDirectEval P fs := by
  rcases fs with _ | ⟨f, _ | ⟨g, fs⟩⟩
  · rfl
  · cases f <;> rfl
  · cases f with
    | resumed c d => rfl
    | alg id pc L d =>
      show (match Nat.beq id n%"ParseText" with | true => says P n%"PerformEval" n%"direct" (some n%"direct-eval") (F.frame g) | false => false) = _
      rw [says_eq hF]
      rfl

/-- Whether a value is the object at an address. -/
def isObjectAt (o : Ref) : Value M → Bool
  | .obj r => Nat.beq r o
  | _ => false

/-- Whether a value is the Record at an address. -/
def isRecordAt (e : Ref) : Value M → Bool
  | .record r => Nat.beq r e
  | _ => false

theorem isObjectAt_eq (hF : F.Knows K) (o : Ref) (v : Value M) : isObjectAt (F.addr o) (F.val v) = isObjectAt o v := by
  cases v with
  | obj r => exact F.beq_addr r o
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem isRecordAt_eq (hF : F.Knows K) (e : Ref) (v : Value M) : isRecordAt (F.addr e) (F.val v) = isRecordAt e v := by
  cases v with
  | record r => exact F.beq_addr r e
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem isBeingJoined_eq (hF : F.Knows K) (P : Machine.Program) (o : Ref) (fs : List (Frame M.toSorts)) :
    isBeingJoined P (F.addr o) (fs.map F.frame) = isBeingJoined P o fs := by
  have of (o : Ref) (fs : List (Frame M.toSorts)) : isBeingJoined P o fs = fs.any fun f => match f with
      | .alg id .. => match Nat.beq id n%"%Array.prototype.join%", Nat.beq id n%"%Array.prototype.toLocaleString%" with
        | true, _ => isObjectAt o (aliasOf P n%"O" f)
        | _, true => isObjectAt o (aliasOf P n%"array" f)
        | _, _ => false
      | .resumed .. => false := by
    unfold isBeingJoined
    congr 1
    funext f
    cases f with
    | resumed c d => rfl
    | alg id pc L d => simp only; cases Nat.beq id n%"%Array.prototype.join%" <;> cases Nat.beq id n%"%Array.prototype.toLocaleString%" <;> rfl
  rw [of, of, List.any_map]
  congr 1
  funext f
  simp only [Function.comp, aliasOf_frame, isObjectAt_eq hF]
  cases f <;> rfl

/-! ## The predicates of the text -/

/-- Whether it is known of each literal in the first column of a table, up to the one that is the same as a value, whether it is that. -/
def Knowledge.knowsRows (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (byValue : Bool) (v : Value M) : List (Lit × Lit) → Bool
  | [] => true
  | (k, _) :: rows => match Prim.literal E σ k with
    | .ok w => match K.sameIn byValue v w with
      | some true => true
      | some false => K.knowsRows E σ byValue v rows
      | none => false
    | .error _ => true

/-- Whether no unknown is in what a predicate looks at beside its arguments: in the store, in a table, or in what the implementation answers. -/
def Knowledge.clearBehind (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) : Pred → List (Value M) → Bool
  | .hasDuplicates, .list r :: _ => K.clears (M.elems σ r)
  | .isInTable, .enum table :: v :: more => match E.prog.tables.find? table with
    | some rows => K.knowsRows E σ (!more.isEmpty) v rows
    | none => true
  | .isPrimaryTimeZone, [.str s] => match M.implementation n%"primaryTimeZone" [.str s] σ with
    | some (.ok (v, _)) => K.clear v
    | _ => true
  | _, _ => true

/-- What a predicate says, when that is so whatever the unknowns are. -/
def Knowledge.asks (K : Knowledge M.toSorts) (E : Env M) (σ : M.Store) (p : Pred) (vs : List (Value M)) : Except Fault Bool :=
  match K.clears vs && K.clearBehind E σ p vs with
  | true => predicate E σ p vs
  | false => .error unknownFault

theorem anySame_eq (hF : F.Knows K) (b : Bool) {v : Value M} (hv : K.clear v = true) : ∀ {vs : List (Value M)}, K.clears vs = true →
    (vs.map F.val).any (sameIn b (F.val v)) = vs.any (sameIn b v)
  | [], _ => rfl
  | w :: ws, h => by
    have h := K.clears_cons h
    simp only [List.map_cons, List.any_cons, sameIn_eq hF b v w hv h.1, anySame_eq hF b hv h.2]

theorem hasDuplicatesByValue_eq (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true →
    hasDuplicates isSameByValue (vs.map F.val) = hasDuplicates isSameByValue vs
  | [], _ => rfl
  | v :: vs, h => by
    have h := K.clears_cons h
    have this : (vs.map F.val).any (isSameByValue (F.val v)) = vs.any (isSameByValue v) := anySame_eq hF true h.1 h.2
    simp only [List.map_cons, hasDuplicates, hasDuplicatesByValue_eq hF h.2, this]

theorem isInRows_same (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {byValue : Bool} {v : Value M} : ∀ {rows : List (Lit × Lit)},
    K.knowsRows E σ byValue v rows = true → SameAnswer (Prim.isInRows E (sameIn byValue v) σ rows) (Prim.isInRows (F.env E) (sameIn byValue (F.val v)) τ rows)
  | [], _ => fun _ h => h
  | (k, _) :: rows, hk => by
    unfold Knowledge.knowsRows at hk
    unfold Prim.isInRows
    rw [literal_eq h hF hR]
    cases hl : Prim.literal E σ k with
    | error => exact fun _ h => by cases h
    | ok w =>
      rw [hl] at hk
      simp only [Except.map]
      cases hs : K.sameIn byValue v w with
      | none => simp only [hs] at hk; cases hk
      | some b =>
        rw [Knowledge.sameIn_sound hF hs, Knowledge.sameIn_here hs]
        cases b with
        | true => exact fun _ h => h
        | false => simp only [hs] at hk; exact isInRows_same h hF hR hk

/-- A predicate says of the arguments what it says of them with the unknowns filled in. -/
abbrev AsksAlike (F : Filling M.toSorts) (E : Env M) (σ τ : M.Store) (p : Pred) (vs : List (Value M)) : Prop :=
  SameAnswer (predicate E σ p vs) (predicate (F.env E) τ p (vs.map F.val))

namespace Preds
variable (vs : List (Value M))

/-! ### By the arguments and the calls -/

theorem isIntegerIndex (hF : F.Knows K) (hc : K.clears vs = true) : AsksAlike F E σ τ .isIntegerIndex vs := by
  by_arguments
  next v =>
  cases v with
  | sym r => rw [List.map_cons, hF.sym (hF.clear_sym (K.clears_cons hc).1)]; exact fun _ h => h
  | _ => exact fun _ h => h

theorem sameNode (hF : F.Knows K) (hc : K.clears vs = true) : AsksAlike F E σ τ .sameNode vs := by
  by_arguments
  next v w => exact .of_eq (congrArg Except.ok (isSame_eq hF v w (K.clears_cons hc).1 (K.clears_cons (K.clears_cons hc).2).1))

theorem isWithin : AsksAlike F E σ τ .isWithin vs := by
  by_arguments
  next t n t' m => exact .of_eq (congrArg (fun b => Except.ok (b && n.isWithin m)) (F.beq_addr t t'))

theorem contextStackEmpty : AsksAlike F E σ τ .contextStackEmpty vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok List.isEmpty_map)

theorem isForParseJSON : AsksAlike F E σ τ .isForParseJSON vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isRunning_eq _ _))

theorem isSortingTypedArray : AsksAlike F E σ τ .isSortingTypedArray vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isSortingTypedArray_eq _))

theorem isDirectEval (hF : F.Knows K) : AsksAlike F E σ τ .isDirectEval vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isDirectEval_eq hF _ _))

theorem isBeingJoined (hF : F.Knows K) : AsksAlike F E σ τ .isBeingJoined vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isBeingJoined_eq hF _ _ _))

theorem isForCatchClause (hF : F.Knows K) : AsksAlike F E σ τ .isForCatchClause vs := by
  by_arguments
  next r =>
  refine .of_eq (congrArg Except.ok ?_)
  show (E.callers.map F.frame).any (fun f => isRecordAt (F.addr r) (aliasOf E.prog n%"catchEnv" f)) = E.callers.any fun f => isRecordAt r (aliasOf E.prog n%"catchEnv" f)
  rw [List.any_map]
  exact congrArg E.callers.any (funext fun f => by simp only [Function.comp, aliasOf_frame, isRecordAt_eq hF])

/-! ### By the store -/

variable (h : Fills M F R) (hR : R σ τ)
include h hR

theorem hasBinding : AsksAlike F E σ τ .hasBinding vs := by
  by_arguments
  next env n => exact .of_eq (congrArg Except.ok (show (M.binding τ (F.addr env) n).isSome = (M.binding σ env n).isSome by rw [h.binding env n hR, Option.isSome_map]))

theorem isFullyPopulated : AsksAlike F E σ τ .isFullyPopulated vs := by
  by_arguments
  exact .of_eq (congrArg Except.ok (isFullyPopulated_eq h hR _))

theorem isEmpty : AsksAlike F E σ τ .isEmpty vs := by
  by_arguments
  exact .of_eq (congrArg (fun n => Except.ok (Nat.beq n 0)) (h.length _ hR))

theorem hasUseStrictDirective : AsksAlike F E σ τ .hasUseStrictDirective vs := by
  by_arguments
  exact .of_eq (hasUseStrict_eq h hR _ _)

theorem isInstanceOf : AsksAlike F E σ τ .isInstanceOf vs := by
  by_arguments
  next t s a b =>
  show SameAnswer _ (match Prim.textOf τ (F.addr t) (.term a b) with | some u => .ok (M.strIs u s) | none => badTest)
  rw [textOf_eq h hR]
  exact fun _ h => h

theorem hasCodePointsOtherThan : AsksAlike F E σ τ .hasCodePointsOtherThan vs := by
  by_arguments 4
  next v r =>
  show SameAnswer
    (match Prim.characterNumbers σ v, codePointsIn σ (M.elems σ r) with
      | some cs, some allowed => .ok (cs.any fun c => !allowed.any (Nat.beq c)) | _, _ => badTest)
    (match Prim.characterNumbers τ (F.val v), codePointsIn τ (M.elems τ (F.addr r)) with
      | some cs, some allowed => .ok (cs.any fun c => !allowed.any (Nat.beq c)) | _, _ => badTest)
  rw [h.elems r hR]
  cases hv : Prim.characterNumbers σ v with
  | none => exact fun _ h => by cases h
  | some cs => cases hr : codePointsIn σ (M.elems σ r) with
    | none => exact fun _ h => by cases h
    | some allowed => rw [characterNumbers_sound h hR hv, codePointsIn_sound h hR hr]; exact fun _ h => h

theorem hasRepeatedCodePoint : AsksAlike F E σ τ .hasRepeatedCodePoint vs := by
  by_arguments 2
  next v =>
  show SameAnswer (match Prim.characterNumbers σ v with | some cs => .ok (hasRepeated cs) | none => badTest)
    (match Prim.characterNumbers τ (F.val v) with | some cs => .ok (hasRepeated cs) | none => badTest)
  cases hv : Prim.characterNumbers σ v with
  | none => exact fun _ h => by cases h
  | some cs => rw [characterNumbers_sound h hR hv]; exact fun _ h => h

theorem isSingleCodePoint : AsksAlike F E σ τ .isSingleCodePoint vs := by
  by_arguments 6
  next v c =>
  show SameAnswer (match Prim.codePointsVal σ v with | some [d] => .ok (Nat.beq c d) | some _ => .ok false | none => badTest)
    (match Prim.codePointsVal τ (F.val v) with | some [d] => .ok (Nat.beq c d) | some _ => .ok false | none => badTest)
  cases hv : Prim.codePointsVal σ v with
  | none => exact fun _ h => by cases h
  | some cs => rw [codePointsVal_sound h hR hv]; exact fun _ h => h

theorem isJsonText : AsksAlike F E σ τ .isJsonText vs := by
  by_arguments 2
  next v =>
  show SameAnswer (match Prim.codePointsVal σ v with | some cs => isMatchedBy E cs n%"JSONText" | none => badTest)
    (match Prim.codePointsVal τ (F.val v) with | some cs => isMatchedBy E cs n%"JSONText" | none => badTest)
  cases hv : Prim.codePointsVal σ v with
  | none => exact fun _ h => by cases h
  | some cs => rw [codePointsVal_sound h hR hv]; exact fun _ h => h

theorem isValidUtf8 : AsksAlike F E σ τ .isValidUtf8 vs := by
  by_arguments
  next r =>
  show SameAnswer _ (match Prim.unitsOfVals (M.elems τ (F.addr r)) with | some octets => .ok (Prim.decodeOctets octets).isSome | none => badTest)
  rw [h.elems r hR, unitsOfVals_eq]
  exact fun _ h => h

theorem isNestedWithin : AsksAlike F E σ τ .isNestedWithin vs := by
  by_arguments
  exact .of_eq (aroundIsAny_eq h hR _ _ _ _)

theorem isContainedWithin : AsksAlike F E σ τ .isContainedWithin vs := by
  by_arguments
  exact .of_eq (aroundIsAny_eq h hR _ _ _ _)

theorem isBodyOf : AsksAlike F E σ τ .isBodyOf vs := by
  by_arguments
  exact .of_eq (aroundIs_eq h hR _ _ _)

theorem hasSlotNamed : AsksAlike F E σ τ .hasSlotNamed vs := by
  by_arguments
  next r f => exact .of_eq (congrArg Except.ok (show isThere (M.field τ (F.addr r) f) = isThere (M.field σ r f) by rw [h.field r f hR, isThere_eq]))

theorem hasSlotsOf : AsksAlike F E σ τ .hasSlotsOf vs := by
  by_arguments
  next r k =>
  show SameAnswer _ (match E.prog.slots.find? k with | some fs => .ok (fs.all fun f => isThere (M.field τ (F.addr r) f)) | none => .error (.unsupported k))
  simp only [h.field r _ hR, isThere_eq]
  exact fun _ h => h

theorem hasNoOwnProperties : AsksAlike F E σ τ .hasNoOwnProperties vs := by
  by_arguments
  next r => exact .of_eq (congrArg Except.ok (show (M.propKeys τ (F.addr r)).isEmpty = (M.propKeys σ r).isEmpty by rw [h.propKeys r hR, List.isEmpty_map]))

theorem allConfigurable : AsksAlike F E σ τ .allConfigurable vs := by
  by_arguments
  next r =>
  refine .of_eq (congrArg Except.ok ?_)
  show Machine.allConfigurable τ (F.addr r) (M.propKeys τ (F.addr r)) = _
  rw [h.propKeys r hR]
  exact allConfigurable_eq h hR r _

variable (hF : F.Knows K)
include hF

theorem hasDuplicates (hc : K.clearBehind E σ .hasDuplicates vs = true) : AsksAlike F E σ τ .hasDuplicates vs := by
  by_arguments
  next r =>
    refine .of_eq ?_
    show Except.ok (Machine.hasDuplicates isSame (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSame (M.elems σ r))
    rw [h.elems r hR, hasDuplicates_eq hF hc]
  next r _ _ =>
    refine .of_eq ?_
    show Except.ok (Machine.hasDuplicates isSameByValue (M.elems τ (F.addr r))) = Except.ok (Machine.hasDuplicates isSameByValue (M.elems σ r))
    rw [h.elems r hR, hasDuplicatesByValue_eq hF hc]

theorem hasNoFields : AsksAlike F E σ τ .hasNoFields vs := by
  by_arguments
  next d =>
  refine .of_eq ?_
  show (Prim.allFieldsOf τ (F.addr d)).map (·.isEmpty) = (Prim.allFieldsOf σ d).map (·.isEmpty)
  rw [allFieldsOf_eq h hF hR]
  cases Prim.allFieldsOf σ d with
  | error e => rfl
  | ok fs => exact congrArg Except.ok List.isEmpty_map

theorem hasOwnProperty (hc : K.clears vs = true) : AsksAlike F E σ τ .hasOwnProperty vs := by
  by_arguments 4
  next o k =>
  refine .of_eq ?_
  show (match (F.val k).key? with | some k => .ok (M.prop τ (F.addr o) k).isSome | none => badTest : Except Fault Bool) =
    match k.key? with | some k => .ok (M.prop σ o k).isSome | none => badTest
  rw [hF.key? (K.clears_cons (K.clears_cons hc).2).1]
  cases k.key? with
  | none => rfl
  | some k => exact congrArg Except.ok (show (M.prop τ (F.addr o) (F.key k)).isSome = (M.prop σ o k).isSome by rw [h.prop o k hR, Option.isSome_map])

theorem hasFieldNamed (hc : K.clears vs = true) : AsksAlike F E σ τ .hasFieldNamed vs := by
  by_arguments 4
  next r n => exact hasFieldNamed_same h hF hR r (K.clears_cons (K.clears_cons hc).2).1

theorem hasOnlyUtc : AsksAlike F E σ τ .hasOnlyUtc vs := by
  by_arguments
  have ha : AnswerFilled F R (M.implementation n%"hasOnlyUtc" [] σ) (M.implementation n%"hasOnlyUtc" [] τ) := h.implementation _ [] hR fun _ hv => by cases hv
  refine .of_eq ?_
  show Except.ok (match M.implementation n%"hasOnlyUtc" [] τ with | some (.ok (.bool b, _)) => b | _ => true) =
    Except.ok (match M.implementation n%"hasOnlyUtc" [] σ with | some (.ok (.bool b, _)) => b | _ => true)
  revert ha
  generalize M.implementation n%"hasOnlyUtc" [] σ = x, M.implementation n%"hasOnlyUtc" [] τ = y
  intro ha
  cases ha with
  | none | error => rfl
  | @ok v => by_value v hF

theorem isPrimaryTimeZone (hs : K.clearBehind E σ .isPrimaryTimeZone vs = true) : AsksAlike F E σ τ .isPrimaryTimeZone vs := by
  by_arguments
  next s =>
  have ha : AnswerFilled F R (M.implementation n%"primaryTimeZone" [.str s] σ) (M.implementation n%"primaryTimeZone" [.str s] τ) :=
    h.implementation _ [.str s] hR fun v hv => by rw [List.mem_singleton.1 hv]; rfl
  refine .of_eq ?_
  show Except.ok (match M.implementation n%"primaryTimeZone" [.str s] τ with | some (.ok (.str primary, _)) => M.strIs s primary | _ => M.strIs s (M.strLit u%"UTC")) =
    Except.ok (match M.implementation n%"primaryTimeZone" [.str s] σ with | some (.ok (.str primary, _)) => M.strIs s primary | _ => M.strIs s (M.strLit u%"UTC"))
  have hs : (match M.implementation n%"primaryTimeZone" [.str s] σ with | some (.ok (v, _)) => K.clear v | _ => true) = true := hs
  revert ha hs
  generalize M.implementation n%"primaryTimeZone" [.str s] σ = x, M.implementation n%"primaryTimeZone" [.str s] τ = y
  intro ha hs
  cases ha with
  | none | error => rfl
  | @ok v => cases v with
    | sym r => rw [hF.sym (hF.clear_sym hs)]
    | _ => rfl

theorem isPropertyValue (hc : K.clears vs = true) : AsksAlike F E σ τ .isPropertyValue vs := by
  by_arguments
  next p v =>
  exact .of_eq (congrArg (fun o : Option Name => Except.ok o.isSome)
    (canonicalValue_eq h hR (hF.isUnknown (K.clears_cons hc).1) (hF.isUnknown (K.clears_cons (K.clears_cons hc).2).1)))

theorem isInTable (hs : K.clearBehind E σ .isInTable vs = true) : AsksAlike F E σ τ .isInTable vs := by
  by_arguments
  next t v more =>
  show SameAnswer (match E.prog.tables.find? t with | some rows => Prim.isInRows E (sameIn (!more.isEmpty) v) σ rows | none => .error (.unsupported t))
    (match E.prog.tables.find? t with | some rows => Prim.isInRows (F.env E) (sameIn (!(more.map F.val).isEmpty) (F.val v)) τ rows | none => .error (.unsupported t))
  rw [List.isEmpty_map]
  have hs : (match E.prog.tables.find? t with | some rows => K.knowsRows E σ (!more.isEmpty) v rows | none => true) = true := hs
  revert hs
  cases E.prog.tables.find? t with
  | none => exact fun _ _ h => h
  | some rows => exact fun hs => isInRows_same h hF hR hs

theorem keepsPrefix : AsksAlike F E σ τ .keepsPrefix vs := by
  by_arguments
  next r =>
  show SameAnswer _ (match Prim.algorithmOf τ (F.addr r) with | some a => .ok (M.keepsPrefix a) | none => badTest)
  rw [algorithmOf_eq h hF hR]
  exact fun _ h => h

theorem hasCanonical : AsksAlike F E σ τ .hasCanonical vs := by
  by_arguments
  next A r c =>
  show SameAnswer _ (match Prim.flagsOf τ (F.addr r) with | some (u, i) => .ok (Prim.hasCanonical M.unicode u i A.chars c) | none => badTest)
  rw [flagsOf_eq h hF hR]
  exact fun _ h => h

theorem isIntrinsicName : AsksAlike F E σ τ .isIntrinsicName vs := by
  by_arguments
  next s =>
  refine .of_eq (congrArg Except.ok ?_)
  show (Prim.intrinsic (F.env E) (Prim.nameOfUnits 0 (M.strUnits s)) τ).isSome = _
  rw [intrinsic_eq h hF hR, Option.isSome_map]

end Preds

/-- spec 025 FR2: what is said of a predicate is so, whatever the unknowns are and wherever the cells are. -/
theorem Knowledge.asks_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {p : Pred} {vs : List (Value M)} {b : Bool} (hb : K.asks E σ p vs = .ok b) :
    predicate (F.env E) τ p (vs.map F.val) = .ok b := by
  unfold Knowledge.asks at hb
  split at hb
  case h_2 => cases hb
  next ha =>
  simp only [Bool.and_eq_true] at ha
  obtain ⟨hc, hs⟩ := ha
  suffices same : AsksAlike F E σ τ p vs from same b hb
  cases p with
  -- by the arguments alone
  | isFinite | isEven | isOdd | hasAtMostDigits | sameCodeUnits | isStrictModeCode | productionMatches | hasParameter | isMatchedBy | startsWith | startsWithDigits | isReached | has
  | isDeleteError | startsBefore | hasOnlyCharacters | hasOnlyOneCharacter | canCreateDataBlock | canCreateSharedDataBlock | hasDateTimeString | isSuspended | hostSupports
  | hostIsBrowser | implementationDecides => by_arguments
  -- turned into code by lowering
  | isReservedWord | hasDuplicateProto | duplicatesAreFunctions | hasPrivateNameConflict | areReplaceable | isInCriticalSection => by_arguments
  | isIntegerIndex => exact Preds.isIntegerIndex vs hF hc
  | sameNode => exact Preds.sameNode vs hF hc
  | isWithin => exact Preds.isWithin vs
  | contextStackEmpty => exact Preds.contextStackEmpty vs
  | isForParseJSON => exact Preds.isForParseJSON vs
  | isSortingTypedArray => exact Preds.isSortingTypedArray vs
  | isDirectEval => exact Preds.isDirectEval vs hF
  | isBeingJoined => exact Preds.isBeingJoined vs hF
  | isForCatchClause => exact Preds.isForCatchClause vs hF
  | isDataProperty | isAccessorProperty => exact propertyIs_same h hF hR (fun p => by cases p <;> rfl) hc
  | isUninitialized | isMutable | isStrictBinding | isDeletable | isIndirect => exact bindingIs_same h hR (fun b => by cases b <;> rfl) vs
  | hasBinding => exact Preds.hasBinding vs h hR
  | isFullyPopulated => exact Preds.isFullyPopulated vs h hR
  | isEmpty => exact Preds.isEmpty vs h hR
  | hasUseStrictDirective => exact Preds.hasUseStrictDirective vs h hR
  | isInstanceOf => exact Preds.isInstanceOf vs h hR
  | hasCodePointsOtherThan => exact Preds.hasCodePointsOtherThan vs h hR
  | hasRepeatedCodePoint => exact Preds.hasRepeatedCodePoint vs h hR
  | isSingleCodePoint => exact Preds.isSingleCodePoint vs h hR
  | isJsonText => exact Preds.isJsonText vs h hR
  | isValidUtf8 => exact Preds.isValidUtf8 vs h hR
  | isNestedWithin => exact Preds.isNestedWithin vs h hR
  | isContainedWithin => exact Preds.isContainedWithin vs h hR
  | isBodyOf => exact Preds.isBodyOf vs h hR
  | hasSlotNamed => exact Preds.hasSlotNamed vs h hR
  | hasSlotsOf => exact Preds.hasSlotsOf vs h hR
  | hasNoOwnProperties => exact Preds.hasNoOwnProperties vs h hR
  | allConfigurable => exact Preds.allConfigurable vs h hR
  | hasDuplicates => exact Preds.hasDuplicates vs h hR hF hs
  | hasNoFields => exact Preds.hasNoFields vs h hR hF
  | hasOwnProperty => exact Preds.hasOwnProperty vs h hR hF hc
  | hasFieldNamed => exact Preds.hasFieldNamed vs h hR hF hc
  | hasOnlyUtc => exact Preds.hasOnlyUtc vs h hR hF
  | isPrimaryTimeZone => exact Preds.isPrimaryTimeZone vs h hR hF hs
  | isPropertyValue => exact Preds.isPropertyValue vs h hR hF hc
  | isInTable => exact Preds.isInTable vs h hR hF hs
  | keepsPrefix => exact Preds.keepsPrefix vs h hR hF
  | hasCanonical => exact Preds.hasCanonical vs h hR hF
  | isIntrinsicName => exact Preds.isIntrinsicName vs h hR hF

end Facts
