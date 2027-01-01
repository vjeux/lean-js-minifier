import Facts.Terms

/-!
# Cases

What a program does next can depend on an unknown: whether the count is more than 10. One run doesn't say it then, but a run that knows the answer does, and the answer is only one thing
more that is known (`Knowledge.assume`). So a run is done once for each answer. A tree of `Cases` says which questions are asked on the way, and which terms are computed, and has
something at each leaf. What a check finds right at every leaf, with what is known there, is so whatever the unknowns are: their values lead to one of the leaves
(`Cases.goTo_sound`, spec 025 FR6). Whoever makes the tree is not trusted.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-! ## Questions -/

/-- Whether an operation gives a Boolean for values of these shapes. -/
def Op.asks : Op → List Shape → Bool
  | .isNaN, [.number] | .less, [.number, .number] | .less, [.string _, .string _] | .same _, [_, _] | .truth, [_] => true
  | _, _ => false

theorem Op.asks_sound {op : Op} {ss : List Shape} {vs : List (Value M)} (h : HaveShapes ss vs) (hs : op.asks ss = true) : ∃ b, op.value vs = some (.bool b) := by
  cases h with
  | nil => cases op <;> cases hs
  | cons h₁ h => cases h with
    | nil => cases h₁ <;> cases op <;> first | (cases hs; done) | exact ⟨_, rfl⟩
    | cons h₂ h => cases h with
      | nil => cases h₁ <;> cases h₂ <;> cases op <;> first | (cases hs; done) | exact ⟨_, rfl⟩
      | cons h₃ h => cases h₁ <;> cases h₂ <;> cases op <;> cases hs

section
variable [DecidableEq (Value M)]

/-- The same, and the answer to a question. -/
def Knowledge.assume (K : Knowledge M.toSorts) (op : Op) (args : List (Value M)) (b : Bool) : Knowledge M.toSorts :=
  { K with make := fun o vs => if o = op ∧ vs = args then some (.bool b) else K.make o vs }

variable {F G : Filling M.toSorts} {K : Knowledge M.toSorts}

theorem shapesOf_assume {op : Op} {args : List (Value M)} {b : Bool} : ∀ vs : List (Value M), (K.assume op args b).shapesOf vs = K.shapesOf vs
  | [] => rfl
  | v :: vs => by
    have hv : (K.assume op args b).shapeOf v = K.shapeOf v := by cases v <;> rfl
    simp only [Knowledge.shapesOf, hv, shapesOf_assume vs]

theorem settled_assume {op : Op} {args : List (Value M)} {b : Bool} (v : Value M) : (K.assume op args b).settled v = K.settled v := by cases v <;> rfl

/-- spec 025 FR6: with the right answer to a question, what is known is still so. -/
theorem Filling.Knows.assume (hF : F.Knows K) (hK : K.Closed) {op : Op} {args : List (Value M)} {b : Bool} (hs : (K.shapesOf args).isSome = true)
    (hv : op.value (args.map F.val) = some (.bool b)) : F.Knows (K.assume op args b) ∧ (K.assume op args b).Closed := by
  have cases_ {o : Op} {vs : List (Value M)} {v : Value M} (h : (K.assume op args b).make o vs = some v) : (o = op ∧ vs = args ∧ v = .bool b) ∨ K.make o vs = some v := by
    have h : (if o = op ∧ vs = args then some (.bool b) else K.make o vs) = some v := h
    split at h
    · next e => cases h; exact .inl ⟨e.1, e.2, rfl⟩
    · exact .inr h
  refine ⟨⟨hF.known, hF.has, fun o vs v w hm hw => ?_⟩, fun o vs v hm => ?_⟩
  · rcases cases_ hm with ⟨rfl, rfl, rfl⟩ | hm
    · rw [hv] at hw; cases hw; rfl
    · exact hF.made o vs v w hm hw
  · rw [shapesOf_assume, settled_assume]
    rcases cases_ hm with ⟨rfl, rfl, rfl⟩ | hm
    · exact ⟨hs, rfl⟩
    · exact hK o vs v hm

end

/-! ## The tree -/

/-- A tree of cases. On the way to a leaf there are terms, and questions about what is known there. -/
inductive Cases (S : Sorts) (α : Type) where
  | leaf (a : α)
  | term (t : Term S) (rest : Cases S α)
  | ask (op : Op) (args : List (Val S)) (yes no : Cases S α)

variable {α : Type}

/-- All terms of the tree. -/
def Cases.terms {S : Sorts} : Cases S α → List (Term S)
  | .leaf _ => []
  | .term t rest => t :: rest.terms
  | .ask _ _ yes no => yes.terms ++ no.terms

/-- What is at a leaf, what is known there, and a filling with the values of the terms on the way. -/
structure Arrival (S : Sorts) (α : Type) where
  leaf : α
  known : Knowledge S
  filling : Filling S

section
variable [DecidableEq (Value M)]

/-- Whether each term fits, each question is one, and the test says yes at each leaf, with what is known there. -/
def Cases.check (test : Knowledge M.toSorts → α → Bool) : Cases M.toSorts α → Knowledge M.toSorts → Bool
  | .leaf a, K => test K a
  | .term t rest, K => t.fits K && rest.check test (K.also t)
  | .ask op args yes no, K => (match K.shapesOf args with | some ss => op.asks ss | none => false) &&
      yes.check test (K.assume op args true) && no.check test (K.assume op args false)

/-- Where the values of the unknowns lead. -/
def Cases.goTo (F : Filling M.toSorts) : Cases M.toSorts α → Knowledge M.toSorts → Arrival M.toSorts α
  | .leaf a, K => ⟨a, K, F⟩
  | .term t rest, K => rest.goTo (F.also t) (K.also t)
  | .ask op args yes no, K => match op.value (args.map F.val) with
    | some (.bool true) => yes.goTo F (K.assume op args true)
    | _ => no.goTo F (K.assume op args false)

variable {F G : Filling M.toSorts} {K : Knowledge M.toSorts} {test : Knowledge M.toSorts → α → Bool}

/-- What a question comes to: its answer, and the leaves of that branch. -/
theorem Cases.goTo_ask (hF : F.Knows K) (hK : K.Closed) {op : Op} {args : List (Value M)} {yes no : Cases M.toSorts α} (h : (Cases.ask op args yes no).check test K = true) :
    (K.shapesOf args).isSome = true ∧ ∃ b, op.value (args.map F.val) = some (.bool b) ∧ F.Knows (K.assume op args b) ∧ (K.assume op args b).Closed ∧
      (match b with | true => yes | false => no).check test (K.assume op args b) = true ∧
      (Cases.ask op args yes no).goTo F K = (match b with | true => yes | false => no).goTo F (K.assume op args b) := by
  simp only [Cases.check, Bool.and_eq_true] at h
  obtain ⟨⟨hq, hy⟩, hn⟩ := h
  split at hq
  case h_2 => cases hq
  next ss hss =>
  obtain ⟨b, hb⟩ := Op.asks_sound (shapesOf_have hF hss) hq
  have hs : (K.shapesOf args).isSome = true := by rw [hss]; rfl
  obtain ⟨h₁, h₂⟩ := hF.assume hK hs hb
  refine ⟨hs, b, hb, h₁, h₂, ?_, ?_⟩
  · cases b with
    | true => exact hy
    | false => exact hn
  · simp only [Cases.goTo, hb]
    cases b <;> rfl

/-- spec 025 FR6: what is right at every leaf is right at the one that the values of the unknowns lead to, and what is known there is so. -/
theorem Cases.goTo_sound : ∀ {c : Cases M.toSorts α} {F : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K → K.Closed → c.check test K = true →
    (c.goTo F K).filling.Knows (c.goTo F K).known ∧ (c.goTo F K).known.Closed ∧ test (c.goTo F K).known (c.goTo F K).leaf = true
  | .leaf _, _, _, hF, hK, h => ⟨hF, hK, h⟩
  | .term t rest, F, K, hF, hK, h => by
    simp only [Cases.check, Bool.and_eq_true] at h
    have next := hF.also hK h.1
    exact Cases.goTo_sound (c := rest) (F := F.also t) next.1 next.2 h.2
  | .ask op args yes no, F, K, hF, hK, h => by
    obtain ⟨_, b, _, h₁, h₂, hc, e⟩ := Cases.goTo_ask hF hK h
    rw [e]
    cases b with
    | true => exact Cases.goTo_sound (c := yes) h₁ h₂ hc
    | false => exact Cases.goTo_sound (c := no) h₁ h₂ hc

/-- Two fillings that say the same of the unknowns lead to the same leaf, and say the same of the terms on the way. -/
theorem Cases.goTo_same : ∀ {c : Cases M.toSorts α} {F G : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K → K.Closed → c.check test K = true → F.unknown = G.unknown →
    (c.goTo F K).leaf = (c.goTo G K).leaf ∧ (c.goTo F K).known = (c.goTo G K).known ∧ (c.goTo F K).filling.unknown = (c.goTo G K).filling.unknown
  | .leaf _, _, _, _, _, _, _, hu => ⟨rfl, rfl, hu⟩
  | .term t rest, F, G, K, hF, hK, h, hu => by
    simp only [Cases.check, Bool.and_eq_true] at h
    have next := hF.also hK h.1
    have hs : (K.shapesOf t.args).isSome = true := by
      have := h.1
      simp only [Term.fits, Bool.and_eq_true] at this
      have := this.2
      split at this
      · next hss => rw [hss]; rfl
      · cases this
    refine Cases.goTo_same (c := rest) (F := F.also t) (G := G.also t) next.1 next.2 h.2 (funext fun r => ?_)
    show (if (r : Nat) = t.ref then t.value F else F.unknown r) = if (r : Nat) = t.ref then t.value G else G.unknown r
    rw [value_same hu hs hF, hu]
  | .ask op args yes no, F, G, K, hF, hK, h, hu => by
    obtain ⟨hs, b, hb, h₁, h₂, hc, e⟩ := Cases.goTo_ask hF hK h
    have hb' : op.value (args.map G.val) = some (.bool b) := by rw [← hb, shapesOf_map (fun r _ => congrFun hu r) hF.unknown_ne hs]
    rw [e]
    simp only [Cases.goTo, hb']
    cases b with
    | true => exact Cases.goTo_same (c := yes) h₁ h₂ hc hu
    | false => exact Cases.goTo_same (c := no) h₁ h₂ hc hu

/-- The cells are where they were. -/
theorem Cases.goTo_addr : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts), (c.goTo F K).filling.addr = F.addr
  | .leaf _, _, _ => rfl
  | .term t rest, F, K => Cases.goTo_addr rest (F.also t) (K.also t)
  | .ask op args yes no, F, K => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_addr yes F _
    · exact Cases.goTo_addr no F _

/-- On the way nothing changes but what the Symbols of the terms are. -/
theorem Cases.goTo_unknown : ∀ (c : Cases M.toSorts α) (F : Filling M.toSorts) (K : Knowledge M.toSorts) {r : Ref}, (∀ t ∈ c.terms, (r : Nat) ≠ t.ref) →
    (c.goTo F K).filling.unknown r = F.unknown r
  | .leaf _, _, _, _, _ => rfl
  | .term t rest, F, K, r, h => (Cases.goTo_unknown rest (F.also t) (K.also t) fun t ht => h t (List.mem_cons_of_mem _ ht)).trans (ite_eq_right (h t List.mem_cons_self))
  | .ask op args yes no, F, K, r, h => by
    unfold Cases.goTo
    split
    · exact Cases.goTo_unknown yes F _ fun t ht => h t (List.mem_append_left _ ht)
    · exact Cases.goTo_unknown no F _ fun t ht => h t (List.mem_append_right _ ht)

end

end Facts
