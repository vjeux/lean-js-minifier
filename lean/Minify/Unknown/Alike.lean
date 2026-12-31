import Lean.Elab.Tactic
import Minify.Unknown.Store

/-!
# When two results are alike

What an evaluation gives with unknowns, and what it gives with the values in their place (spec 020 FR8). A step that would
look into an unknown stops with a fault of its own, `unknownFault`, of which nothing is said: what comes there depends on what the
unknown is.
-/

namespace Minify

open Ecma Ecma.Machine

/-- What stops a step that would look into an unknown. No step of lean-web's machine stops so. -/
def unknownFault : Fault := .unsupported n%"#unknown"

/-- `y` is `x` with its unknowns filled in, and the store after it; or `x` stopped at an unknown. -/
inductive Alike {M : Model} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) {α β : Type} (to : α → β) : Res M α → Res M β → Prop where
  | ok {a : α} {σ τ : M.Store} (h : R σ τ) : Alike F R to (.ok a σ) (.ok (to a) τ)
  | fail {why : Fault} {σ τ : M.Store} (h : R σ τ) : Alike F R to (.fail why σ) (.fail why τ)
  | unknown {σ : M.Store} {y : Res M β} : Alike F R to (.fail unknownFault σ) y

/-- The same of what gives no store. -/
inductive AlikeE {α β : Type} (to : α → β) : Except Fault α → Except Fault β → Prop where
  | ok {a : α} : AlikeE to (.ok a) (.ok (to a))
  | error {why : Fault} : AlikeE to (.error why) (.error why)
  | unknown {y : Except Fault β} : AlikeE to (.error unknownFault) y

/-- What a step primitive gives. -/
inductive AlikeA {M : Model} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) : Acted M → Acted M → Prop where
  | ok {σ τ : M.Store} {cx : List Ref} (h : R σ τ) : AlikeA F R (.ok σ cx) (.ok τ (cx.map F.addr))
  | fail {why : Fault} {σ τ : M.Store} (h : R σ τ) : AlikeA F R (.fail why σ) (.fail why τ)
  | unknown {σ : M.Store} {y : Acted M} : AlikeA F R (.fail unknownFault σ) y

/-- What an evaluation reads besides the locals and the store, with the unknowns filled in. -/
def Filling.env {M : Model} (F : Filling M.toSorts) (E : Env M) : Env M :=
  ⟨E.prog, E.callers.map F.frame, E.context.map F.addr, F.addr E.agent⟩

/-- None of the arguments is an unknown. -/
def Known {S : Sorts} (F : Filling S) (vs : List (Val S)) : Prop := ∀ v ∈ vs, F.isUnknown v = false

theorem Known.head {S : Sorts} {F : Filling S} {v : Val S} {vs : List (Val S)} (h : Known F (v :: vs)) : F.isUnknown v = false := h v List.mem_cons_self
theorem Known.tail {S : Sorts} {F : Filling S} {v : Val S} {vs : List (Val S)} (h : Known F (v :: vs)) : Known F vs :=
  fun w hw => h w (List.mem_cons_of_mem _ hw)

theorem known_cons {S : Sorts} {F : Filling S} {v : Val S} {vs : List (Val S)} : Known F (v :: vs) ↔ F.isUnknown v = false ∧ Known F vs :=
  ⟨fun h => ⟨h.head, h.tail⟩, fun h w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact h.1
    · exact h.2 w hw⟩

theorem Filling.Pure.isUnknown {S : Sorts} {F : Filling S} (hF : F.Pure) (v : Val S) : F.isUnknown v = false := by
  cases v <;> first
    | rfl
    | exact F.isUnknown_sym.2 (hF _)

/-- Where nothing is an unknown, nothing is asked of the arguments. -/
theorem Filling.Pure.known {S : Sorts} {F : Filling S} (hF : F.Pure) (vs : List (Val S)) : Known F vs := fun v _ => hF.isUnknown v

/-- A value that is known and is of the language keeps its kind. -/
theorem Filling.val_known {S : Sorts} (F : Filling S) {r : Ref} (h : F.isUnknown (.sym r) = false) : F.val (.sym r) = .sym (F.addr r) :=
  F.val_sym (F.isUnknown_sym.1 h)

/-- What an unknown is, or a Symbol: some value of the language. -/
theorem Filling.val_sym_lang {S : Sorts} (F : Filling S) (r : Ref) : ∃ w : LanguageValue S, F.val (.sym r) = w.val := by
  cases h : F.unknown r with
  | some w => exact ⟨w, F.val_sym_unknown h⟩
  | none => exact ⟨⟨.sym (F.addr r), rfl⟩, F.val_sym h⟩

namespace Tactic

open Lean Meta Elab Tactic

/-- What a term is stuck at: the value that the next `match` in it is about, when it is no constructor. Definitions are unfolded on the way. -/
partial def stuckAt (shared : Expr → Bool) (e : Expr) (fuel : Nat := 64) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let e ← Meta.whnfCore e
  let .const n _ := e.getAppFn | return none
  if (← isConstructorApp? e).isSome then return none
  if let some info ← getCasesInfo? n then
    let args := e.getAppArgs
    if h : info < args.size then
      let major ← whnfCore args[info]
      if major.isFVar then return some major
      if shared major then return some major
      -- the value may itself come from a `match`
      if let some x ← stuckAt shared major (fuel - 1) then return some x
      return some major
    return none
  match ← unfoldDefinition? e with
  | some e' => stuckAt shared e' (fuel - 1)
  | none => match ← delta? e with
    | some e' => stuckAt shared e' (fuel - 1)
    | none => return none
where
  /-- Where the value stands that a function goes by, if it is one that goes by cases. -/
  getCasesInfo? (n : Lean.Name) : MetaM (Option Nat) := do
    if let some (.recInfo r) := (← getEnv).find? n then return some r.getMajorIdx
    unless isCasesOnRecursor (← getEnv) n do return none
    let .inductInfo i ← getConstInfo n.getPrefix | return none
    return some (i.numParams + 1 + i.numIndices)

/-- The two sides of a goal that says of them that they are alike. -/
def sides (goal : MVarId) : MetaM (Option (Expr × Expr)) := do
  let args := (← instantiateMVars (← goal.getType)).consumeMData.getAppArgs
  if args.size < 2 then return none
  return some (args[args.size - 2]!, args[args.size - 1]!)

/-- `cases` on each value that the left side of the goal is stuck at. A value that is no variable is only taken when `all` is set: then it is
put in the place of what it is on both sides. -/
partial def peel (all : Bool) (fuel : Nat) (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  if fuel == 0 then return [goal]
  let some (lhs, rhs) ← sides goal | return [goal]
  let some x ← stuckAt (fun e => all && (rhs.find? (· == e)).isSome) lhs | return [goal]
  let (x, goal) ← match x with
    | .fvar x => pure (x, goal)
    | e =>
      unless all do return [goal]
      let (xs, goal) ← goal.generalize #[{ expr := e }]
      pure (xs[0]!, goal)
  let goals ← goal.cases x
  let mut out := []
  for g in goals do
    out := out ++ (← peel all (fuel - 1) g.mvarId)
  return out

/-- A term with its definitions unfolded and its matches taken, until it is a constructor or stuck. -/
partial def reduced (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let e ← Meta.whnfCore e
  if fuel == 0 then return e
  if (← isConstructorApp? e).isSome then return e
  let .const n _ := e.getAppFn | return e
  if (← isProjectionFn n) then return e
  match ← unfoldDefinition? e with
  | some e' => reduced e' (fuel - 1)
  | none => match ← delta? e with
    | some e' => reduced e' (fuel - 1)
    | none => return e

/-- Puts both sides of the goal in that form. -/
def reduceSides (goal : MVarId) : MetaM MVarId := goal.withContext do
  let t := (← instantiateMVars (← goal.getType)).consumeMData
  let args := t.getAppArgs
  let n := args.size
  if n < 2 then return goal
  let args := (args.set! (n - 2) (← reduced args[n - 2]!)).set! (n - 1) (← reduced args[n - 1]!)
  goal.change (mkAppN t.getAppFn args)

/-- `reduce_sides`: unfolds both sides until they are results, or stuck. -/
elab "reduce_sides" : tactic => liftMetaTactic fun g => return [← reduceSides g]

/-- `results`: fails unless both sides are results. -/
elab "results" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some (l, r) ← sides g | throwError "no sides"
    unless (← isConstructorApp? l).isSome && (← isConstructorApp? r).isSome do throwError "a side is no result"

/-- `peel n`: `cases` on the variables that the left side is stuck at, up to `n` one after the other. -/
elab "peel" n:num : tactic => liftMetaTactic fun g => peel false n.getNat g
/-- `peel! n`: the same, also of what is read from the store. -/
elab "peel!" n:num : tactic => liftMetaTactic fun g => peel true n.getNat g

end Tactic

/-- Rewrites what the right side reads from the store to what the left side reads. -/
macro "fill" h:ident hR:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, Filling.val, Filling.vals_eq, Option.map_some, Option.map_none, Fills.kind $h _ $hR,
    Fills.field $h _ _ $hR, Fills.fields $h _ $hR, Fills.elems $h _ $hR, Fills.elem $h _ _ $hR, Fills.length $h _ $hR, Fills.propKeys $h _ $hR,
    Fills.binding $h _ _ $hR, Fills.suspended $h _ $hR, Filling.env, $ls,*])

section
variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What many primitives are made of -/

theorem newList_alike (h : Fills M F R) (hR : R σ τ) (vs : List (Value M)) : Alike F R F.val (Prim.newList vs σ) (Prim.newList (vs.map F.val) τ) := by
  have hr : (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 := h.alloc_ref n%"List" [] hR
  have hs := h.alloc n%"List" [] hR
  show Alike F R F.val (.ok (.list (M.alloc σ n%"List" []).1) (M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 vs))
    (.ok (.list (M.alloc τ n%"List" []).1) (M.setElems (M.alloc τ n%"List" []).2 (M.alloc τ n%"List" []).1 (vs.map F.val)))
  rw [hr]
  exact .ok (h.setElems _ vs hs)

/-- A new List of values that have no unknowns and no addresses in them. -/
theorem newList_alike' (h : Fills M F R) (hR : R σ τ) {vs : List (Value M)} (hv : vs.map F.val = vs) :
    Alike F R F.val (Prim.newList vs σ) (Prim.newList vs τ) := by
  have := newList_alike h hR vs
  rwa [hv] at this

theorem alloc_alike (h : Fills M F R) (hR : R σ τ) (k : Name) (fs : List (Name × Value M)) (to : Ref → Value M) (hto : ∀ r, F.val (to r) = to (F.addr r)) :
    Alike F R F.val (.ok (to (M.alloc σ k fs).1) (M.alloc σ k fs).2) (.ok (to (M.alloc τ k (F.fields fs)).1) (M.alloc τ k (F.fields fs)).2) := by
  rw [h.alloc_ref k fs hR, ← hto]
  exact .ok (h.alloc k fs hR)

theorem fieldOf_there {r : Ref} {f : Name} : M.field σ r f ≠ .absent → Prim.fieldOf σ r f = .ok (M.field σ r f) σ := by
  unfold Prim.fieldOf
  generalize M.field σ r f = v
  intro hv
  cases v <;> first
    | exact absurd rfl hv
    | rfl

theorem fieldOf_absent {r : Ref} {f : Name} (h : M.field σ r f = .absent) : Prim.fieldOf σ r f = .fail (.stuck f) σ := by
  unfold Prim.fieldOf
  rw [h]

theorem fieldOf_alike (h : Fills M F R) (hR : R σ τ) (r : Ref) (f : Name) : Alike F R F.val (Prim.fieldOf σ r f) (Prim.fieldOf τ (F.addr r) f) := by
  have hf := h.field r f hR
  by_cases ha : M.field σ r f = .absent
  · rw [fieldOf_absent ha, fieldOf_absent (hf.trans (by rw [ha]; rfl))]; exact .fail hR
  · rw [fieldOf_there ha, fieldOf_there (by rw [hf]; exact fun e => ha ((F.val_absent_iff _).1 e)), hf]
    exact .ok hR

/-- A result without unknowns or addresses in it. -/
theorem ok_same (hR : R σ τ) {v : Value M} (hv : F.val v = v) : Alike F R F.val (.ok v σ) (.ok v τ) := by
  have := Alike.ok (F := F) (to := F.val) (a := v) hR
  rwa [hv] at this

theorem newString_alike (hR : R σ τ) (us : List Nat) : Alike F R F.val (Prim.newString us σ : Res M (Value M)) (Prim.newString us τ) := by
  unfold Prim.newString
  split
  · exact .ok hR
  · exact .fail hR

theorem defined_alike (hR : R σ τ) (x : Option Math) : Alike F R F.val (Prim.defined x σ : Res M (Value M)) (Prim.defined x τ) := by
  cases x with
  | none => exact .fail hR
  | some x => exact .ok hR

end

/-- A primitive does with unknowns what it does with the values in their place, when none of its arguments is an unknown. -/
def Follows {M : Model} (p : Env M → List (Value M) → M.Store → Res M (Value M)) : Prop :=
  ∀ {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) {E : Env M} {σ τ : M.Store} (_ : R σ τ) (args : List (Value M)),
    Known F args → Alike F R F.val (p E args σ) (p (F.env E) (args.map F.val) τ)

/-- Ends a goal in which both sides are results, or make a List or a String, or read a field. -/
macro "close" h:ident hR:ident : tactic => `(tactic| first
  | with_reducible exact newList_alike $h $hR _
  | ((with_reducible refine newList_alike' $h $hR ?_); rfl)
  | with_reducible exact fieldOf_alike $h $hR _ _
  | with_reducible exact newString_alike $hR _
  | with_reducible exact defined_alike $hR _
  | (reduce_sides; results; first
    | exact .fail $hR
    | exact .ok $hR
    | exact .unknown
    | exact alloc_alike $h $hR _ _ .record fun _ => rfl
    | exact alloc_alike $h $hR _ _ .obj fun _ => rfl))

/-- The same for a value from the store that a primitive takes for one of the specification's: an unknown is none of those. -/
macro "close_read" h:ident hR:ident : tactic => `(tactic| first
  | close $h $hR
  | (obtain ⟨⟨w, hw⟩, e⟩ := Filling.val_sym_lang _ _
     rw [e]
     cases w <;> first
       | (cases hw; done)
       | close $h $hR))

/-- Proves for a primitive that it follows, by cases on its arguments. -/
macro "prim_with" h:ident hR:ident hk:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  peel 12
  all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at $hk:ident)
  all_goals first
    | (reduce_sides; results; exact .fail $hR)
    | (fill $h $hR [$ls,*, $hk:ident]; first
      | close $h $hR
      | (simp only [← List.map_take, ← List.map_drop, ← List.map_reverse, ← List.map_append, ← List.map_replicate]; close $h $hR)
      | (peel! 12; all_goals first
        | close $h $hR
        | close_read $h $hR
        | (simp only [Filling.val, Filling.vals_eq, Option.map_some, Option.map_none, List.map_cons, List.map_nil, ← List.map_replicate]; close $h $hR)))))

/-- The same, without other lemmas about what it is made of. -/
macro "prim" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (intro F R h E σ τ hR args hk; prim_with h hR hk [$ls,*]))

end Minify
