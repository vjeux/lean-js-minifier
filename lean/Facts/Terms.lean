import EcmaEngine.StringCorrect
import Facts.Digits
import Facts.Within

/-!
# The unknowns of a run

Some unknowns are free: nothing is known of them but their shape, such as the count of a page after any number of clicks. The others are terms: an operation of unknowns
that came before, such as that count plus 1, or the text of it. Two runs that compute the same term have the same value there, whatever the free ones are. `Term.fits`
checks a table of terms, and then the values of the free ones give the values of all (spec 025 FR4). Who made the table doesn't matter.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-! ## The shape of what an operation gives -/

/-- How many code units some Strings have together at most. -/
def mostTogether : List Shape → Option Nat
  | [] => some 0
  | .string n :: ss => (mostTogether ss).map (n + ·)
  | .number :: _ => none

/-- What is known of the value that an operation gives, from what is known of its arguments. -/
def Op.shape : Op → List Shape → Option Shape
  | .sum, [.number, .number] => some .number
  | .text, [.number] => some (.string 100)
  | .concat, ss => (mostTogether ss).map .string
  | _, _ => none

/-- Each value has the shape at its place. -/
inductive HaveShapes : List Shape → List (Value M) → Prop where
  | nil : HaveShapes [] []
  | cons {s : Shape} {ss : List Shape} {v : Value M} {vs : List (Value M)} (h : s.Has v) (hs : HaveShapes ss vs) : HaveShapes (s :: ss) (v :: vs)

theorem strings_most : ∀ {ss : List Shape} {vs : List (Value M)} {n : Nat}, HaveShapes ss vs → mostTogether ss = some n →
    ∃ ts, strings vs = some ts ∧ (EcmaEngine.StringCorrect.unitsOfAll ts).length ≤ n
  | _, _, _, .nil, h => by cases h; exact ⟨[], rfl, Nat.le_refl _⟩
  | _, _, n, .cons (s := s) (ss := ss) hv hs, h => by
    cases hv with
    | number x => cases h
    | @string most t ht =>
      simp only [mostTogether, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨ts, hts, hl⟩ := strings_most hs hm
      refine ⟨t :: ts, by simp only [strings, hts, Option.map_some], ?_⟩
      rw [EcmaEngine.StringCorrect.unitsOfAll, List.flatMap_cons, List.length_append, ← M.laws.strLength_eq]
      exact Nat.add_le_add ht hl

/-- spec 025 FR4: an operation gives a value of the shape that is said of it. -/
theorem Op.shape_sound {op : Op} {ss : List Shape} {vs : List (Value M)} {s : Shape} (h : HaveShapes ss vs) (hs : op.shape ss = some s) :
    ∃ w, op.value vs = some w ∧ s.Has w := by
  cases op with
  | sum =>
    cases h with
    | nil => cases hs
    | cons h₁ h => cases h with
      | nil => cases h₁ <;> cases hs
      | cons h₂ h => cases h with
        | nil => cases h₁ <;> cases h₂ <;> cases hs; exact ⟨_, rfl, .number _⟩
        | cons h₃ h => cases h₁ <;> cases h₂ <;> cases hs
  | text =>
    cases h with
    | nil => cases hs
    | cons h₁ h => cases h with
      | nil =>
        cases h₁ with
        | number x =>
          cases hs
          refine ⟨_, rfl, .string _ ?_⟩
          have := numberUnits_short x
          rw [M.laws.strLength_eq, M.laws.strUnits_of _ this.2]
          exact this.1
        | string => cases hs
      | cons h₂ h => cases h₁ <;> cases hs
  | concat =>
    simp only [Op.shape, Option.map_eq_some_iff] at hs
    obtain ⟨n, hn, rfl⟩ := hs
    obtain ⟨ts, hts, hl⟩ := strings_most h hn
    refine ⟨.str (Prim.concatAll 64 ts), by simp only [Op.value, hts, Option.map_some], .string _ ?_⟩
    rw [M.laws.strLength_eq, EcmaEngine.StringCorrect.concatAll_units]
    exact hl

theorem Shape.Has.isLanguageValue {s : Shape} {v : Value M} (h : s.Has v) : v.isLanguageValue = true := by cases h <;> rfl

/-! ## Terms -/

/-- An unknown that an operation gives, with its Symbol. -/
structure Term (S : Sorts) where
  ref : Ref
  op : Op
  args : List (Val S)
  shape : Shape

/-- What is known of a value: of an unknown its shape, and of a Number or a String what it is. -/
def Knowledge.shapeOf (K : Knowledge M.toSorts) : Value M → Option Shape
  | .sym r => K.shape r
  | .num _ => some .number
  | .str s => some (.string (M.strLength s))
  | _ => none

def Knowledge.shapesOf (K : Knowledge M.toSorts) : List (Value M) → Option (List Shape)
  | [] => some []
  | v :: vs => match K.shapeOf v, K.shapesOf vs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

section
variable [DecidableEq (Value M)]

/-- The same, and that the term is the value that its operation gives. -/
def Knowledge.also (K : Knowledge M.toSorts) (t : Term M.toSorts) : Knowledge M.toSorts where
  shape r := if (r : Nat) = t.ref then some t.shape else K.shape r
  make op vs := if op = t.op ∧ vs = t.args then some (.sym t.ref) else K.make op vs

/-- Whether a term fits what is known before it: its Symbol is new, its arguments are not, and it has the shape that its operation gives. -/
def Term.fits (K : Knowledge M.toSorts) (t : Term M.toSorts) : Bool :=
  (K.shape t.ref).isNone && match K.shapesOf t.args with
    | some ss => decide (t.op.shape ss = some t.shape)
    | none => false

/-- What is known with some terms, one after the other, when each fits. -/
def Knowledge.withTerms (K : Knowledge M.toSorts) : List (Term M.toSorts) → Option (Knowledge M.toSorts)
  | [] => some K
  | t :: ts => match t.fits K with
    | true => (K.also t).withTerms ts
    | false => none

end

/-- The value of a term. -/
def Term.value (F : Filling M.toSorts) (t : Term M.toSorts) : Option (LanguageValue M.toSorts) := (t.op.value (t.args.map F.val)).bind Val.language?

/-- The same filling, with the value of a term for its Symbol. -/
def Filling.also (F : Filling M.toSorts) (t : Term M.toSorts) : Filling M.toSorts where
  addr := F.addr
  addr_inj := F.addr_inj
  unknown r := if (r : Nat) = t.ref then t.value F else F.unknown r

def Filling.withTerms (F : Filling M.toSorts) (ts : List (Term M.toSorts)) : Filling M.toSorts := ts.foldl Filling.also F

/-- What is made has arguments of which something is known, and so has the result. -/
def Knowledge.Closed (K : Knowledge M.toSorts) : Prop := ∀ op vs v, K.make op vs = some v → (K.shapesOf vs).isSome = true ∧ (K.shapeOf v).isSome = true

variable {F G : Filling M.toSorts} {K : Knowledge M.toSorts}

theorem shapeOf_has (hF : F.Knows K) {v : Value M} {s : Shape} (h : K.shapeOf v = some s) : s.Has (F.val v) := by
  cases v <;> first
    | (cases h; done)
    | exact hF.val_has (v := .sym _) h
    | (cases h; exact .number _)
    | (cases h; exact .string _ (Nat.le_refl _))

theorem shapesOf_have (hF : F.Knows K) : ∀ {vs : List (Value M)} {ss : List Shape}, K.shapesOf vs = some ss → HaveShapes ss (vs.map F.val)
  | [], _, h => by cases h; exact .nil
  | v :: vs, ss, h => by
    unfold Knowledge.shapesOf at h
    split at h
    · next s ts hs hts => cases h; exact .cons (shapeOf_has hF hs) (shapesOf_have hF hts)
    · cases h

/-- Two fillings that say the same of the unknowns of `K` give the same for a value of which something is known. -/
theorem shapeOf_val (hu : ∀ r, (K.shape r).isSome = true → F.unknown r = G.unknown r) (hk : ∀ r, (K.shape r).isSome = true → F.unknown r ≠ none) {v : Value M}
    (h : (K.shapeOf v).isSome = true) : F.val v = G.val v := by
  cases v <;> first
    | (cases h; done)
    | rfl
    | (rename_i r
       have h : (K.shape r).isSome = true := h
       cases hr : F.unknown r with
       | none => exact absurd hr (hk r h)
       | some w => rw [F.val_sym_unknown hr, G.val_sym_unknown ((hu r h).symm.trans hr)])

theorem shapesOf_map (hu : ∀ r, (K.shape r).isSome = true → F.unknown r = G.unknown r) (hk : ∀ r, (K.shape r).isSome = true → F.unknown r ≠ none) :
    ∀ {vs : List (Value M)}, (K.shapesOf vs).isSome = true → vs.map F.val = vs.map G.val
  | [], _ => rfl
  | v :: vs, h => by
    unfold Knowledge.shapesOf at h
    split at h
    · next s ts hs hts =>
      rw [List.map_cons, List.map_cons, shapeOf_val hu hk (by rw [hs]; rfl), shapesOf_map hu hk (by rw [hts]; rfl)]
    · cases h

theorem Filling.Knows.unknown_ne (hF : F.Knows K) (r : Ref) (h : (K.shape r).isSome = true) : F.unknown r ≠ none := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨w, hw, _⟩ := hF.has r s hs
  rw [hw]; exact fun e => by cases e

section
variable [DecidableEq (Value M)]

theorem shapeOf_also {t : Term M.toSorts} {v : Value M} (h : (K.shapeOf v).isSome = true) : ((K.also t).shapeOf v).isSome = true := by
  cases v <;> first
    | (cases h; done)
    | rfl
    | (show (if _ then some t.shape else _).isSome = true
       split
       · rfl
       · exact h)

theorem shapesOf_also {t : Term M.toSorts} : ∀ {vs : List (Value M)}, (K.shapesOf vs).isSome = true → ((K.also t).shapesOf vs).isSome = true
  | [], _ => rfl
  | v :: vs, h => by
    unfold Knowledge.shapesOf at h
    split at h
    · next s ts hs hts =>
      have h₁ := shapeOf_also (t := t) (v := v) (by rw [hs]; rfl)
      have h₂ := shapesOf_also (t := t) (vs := vs) (by rw [hts]; rfl)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h₁
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h₂
      unfold Knowledge.shapesOf
      rw [ha, hb]; rfl
    · cases h

/-- spec 025 FR4: with a term that fits, its value is known from the others. -/
theorem Filling.Knows.also (hF : F.Knows K) (hK : K.Closed) {t : Term M.toSorts} (ht : t.fits K = true) : (F.also t).Knows (K.also t) ∧ (K.also t).Closed := by
  simp only [Term.fits, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
  obtain ⟨new, ht⟩ := ht
  split at ht
  case h_2 => cases ht
  next ss hss =>
  have hs := of_decide_eq_true ht
  obtain ⟨w, hw, has⟩ := Op.shape_sound (shapesOf_have hF hss) hs
  have hl : ∃ l : LanguageValue M.toSorts, t.value F = some l ∧ l.val = w := by
    have : w.isLanguageValue = true := has.isLanguageValue
    exact ⟨⟨w, this⟩, by rw [Term.value, hw]; exact Val.language?_eq_some.2 rfl, rfl⟩
  obtain ⟨l, hl, rfl⟩ := hl
  have other (r : Ref) (h : (K.shape r).isSome = true) : F.unknown r = (F.also t).unknown r := by
    have ne : ¬ (r : Nat) = t.ref := by rintro e; rw [show r = t.ref from e, new] at h; cases h
    exact (ite_eq_right ne).symm
  have here : (F.also t).unknown t.ref = some l := (ite_eq_left rfl).trans hl
  have val {v : Value M} (h : (K.shapeOf v).isSome = true) : F.val v = (F.also t).val v := shapeOf_val other hF.unknown_ne h
  have vals {vs : List (Value M)} (h : (K.shapesOf vs).isSome = true) : vs.map F.val = vs.map (F.also t).val := shapesOf_map other hF.unknown_ne h
  refine ⟨⟨fun r hr => ?_, fun r s hr => ?_, fun op vs v w hm hv => ?_⟩, fun op vs v hm => ?_⟩
  · have hr : (if (r : Nat) = t.ref then some t.shape else K.shape r) = none := hr
    split at hr
    · cases hr
    · next ne => exact (ite_eq_right ne).trans (hF.known r hr)
  · have hr : (if (r : Nat) = t.ref then some t.shape else K.shape r) = some s := hr
    split at hr
    · next e => cases hr; obtain rfl : r = t.ref := e; exact ⟨l, here, has⟩
    · next ne =>
      obtain ⟨w, hw, h⟩ := hF.has r s hr
      exact ⟨w, (ite_eq_right ne).trans hw, h⟩
  · have hm : (if op = t.op ∧ vs = t.args then some (.sym t.ref) else K.make op vs) = some v := hm
    split at hm
    · next e =>
      cases hm
      obtain ⟨rfl, rfl⟩ := e
      rw [← vals (by rw [hss]; rfl), hw] at hv
      cases hv
      exact (F.also t).val_sym_unknown here
    · have hc := hK op vs v hm
      rw [← vals hc.1] at hv
      rw [← val hc.2]
      exact hF.made op vs v w hm hv
  · have hm : (if op = t.op ∧ vs = t.args then some (.sym t.ref) else K.make op vs) = some v := hm
    split at hm
    · next e =>
      cases hm
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨shapesOf_also (by rw [hss]; rfl), ?_⟩
      show (if (t.ref : Nat) = t.ref then some t.shape else _).isSome = true
      rw [ite_eq_left rfl]; rfl
    · have hc := hK op vs v hm
      exact ⟨shapesOf_also hc.1, shapeOf_also hc.2⟩

/-- spec 025 FR4: the values of the free unknowns give the values of all terms. -/
theorem Filling.Knows.withTerms : ∀ {ts : List (Term M.toSorts)} {F : Filling M.toSorts} {K K' : Knowledge M.toSorts}, F.Knows K → K.Closed → K.withTerms ts = some K' →
    (F.withTerms ts).Knows K'
  | [], _, _, _, hF, _, h => by cases h; exact hF
  | t :: ts, F, K, K', hF, hK, h => by
    unfold Knowledge.withTerms at h
    split at h
    · next ht =>
      have next := hF.also hK ht
      exact Filling.Knows.withTerms (F := F.also t) next.1 next.2 h
    · cases h

end

theorem withTerms_addr : ∀ (ts : List (Term M.toSorts)) (F : Filling M.toSorts), (F.withTerms ts).addr = F.addr
  | [], _ => rfl
  | t :: ts, F => withTerms_addr ts (F.also t)

/-- Terms change nothing but what their own Symbols are. -/
theorem withTerms_unknown : ∀ (ts : List (Term M.toSorts)) (F : Filling M.toSorts) {r : Ref}, (∀ t ∈ ts, (r : Nat) ≠ t.ref) → (F.withTerms ts).unknown r = F.unknown r
  | [], _, _, _ => rfl
  | t :: ts, F, r, h =>
    (withTerms_unknown ts (F.also t) fun t ht => h t (List.mem_cons_of_mem _ ht)).trans (ite_eq_right (h t List.mem_cons_self))

/-- The values of the terms are the same under two fillings that say the same of the unknowns. They have no addresses in them. -/
theorem value_same {t : Term M.toSorts} (h : F.unknown = G.unknown) (hs : (K.shapesOf t.args).isSome = true) (hk : F.Knows K) : t.value F = t.value G := by
  unfold Term.value
  rw [shapesOf_map (fun r _ => congrFun h r) hk.unknown_ne hs]

section
variable [DecidableEq (Value M)]

theorem withTerms_same : ∀ {ts : List (Term M.toSorts)} {F G : Filling M.toSorts} {K K' : Knowledge M.toSorts}, F.Knows K → K.Closed → K.withTerms ts = some K' →
    F.unknown = G.unknown → (F.withTerms ts).unknown = (G.withTerms ts).unknown
  | [], _, _, _, _, _, _, _, h => h
  | t :: ts, F, G, K, K', hF, hK, hts, h => by
    unfold Knowledge.withTerms at hts
    split at hts
    · next ht =>
      have next := hF.also hK ht
      have hs : (K.shapesOf t.args).isSome = true := by
        simp only [Term.fits, Bool.and_eq_true] at ht
        have := ht.2
        split at this
        · next hss => rw [hss]; rfl
        · cases this
      refine withTerms_same (F := F.also t) (G := G.also t) next.1 next.2 hts (funext fun r => ?_)
      show (if (r : Nat) = t.ref then t.value F else F.unknown r) = if (r : Nat) = t.ref then t.value G else G.unknown r
      rw [value_same h hs hF, h]
    · cases hts

end

/-! ## Free unknowns -/

/-- Some unknowns of which nothing is known but their shapes. -/
def Knowledge.free (us : List (Nat × Shape)) : Knowledge M.toSorts where
  shape r := (us.find? fun u => Nat.beq u.1 r).map (·.2)
  make _ _ := none

theorem free_closed (us : List (Nat × Shape)) : (Knowledge.free us : Knowledge M.toSorts).Closed := fun _ _ _ h => by cases h

end Facts
