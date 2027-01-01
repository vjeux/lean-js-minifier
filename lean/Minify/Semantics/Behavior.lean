import Ecma.Machine.Run
import Host.Observation

/-!
# Behaviors of script runs

What a run of the machine shows, without its clock, and when two configurations behave the same
(spec 010 FR2 to FR4). Nothing here says what a JavaScript program does: that is lean-web's machine.
-/

namespace Minify

open Ecma Ecma.Machine

/-! ## What is shown -/

/-- An entry of what a run has shown: an effect, or an error that nothing caught. -/
inductive Entry where
  | effect (e : Host.Effect)
  | error (kind : Host.ErrorKind) (name message : String)
deriving DecidableEq

/-- The effect of an entry that is one. -/
def Entry.effect? : Entry → Option Host.Effect
  | .effect e => some e
  | .error .. => none

/-- The error of an entry that is one: its kind, its name and its message. -/
def Entry.error? : Entry → Option (Host.ErrorKind × String × String)
  | .effect _ => none
  | .error kind name message => some (kind, name, message)

/-- An observation without the steps at which the machine logged what is in it, and without what led to it (spec 010 FR3). lean-web keeps effects and errors in two lists, each with the
number of the step it was logged at. Here they are in one, in the order of these steps: which came first can be seen from outside, how many steps the machine took can't. lean-web also
notes for each entry which event and which promise jobs it goes back to. That can't be seen either. After which event something is shown can be, and the place of an entry says it: runs
are compared for every list of choices, so also for each beginning of one (`ScriptRun.Ends`). -/
structure Shown where
  log : List Entry
  final : String
  exit : Host.Exit
deriving DecidableEq

/-- What is logged, each with its step, in the order of the steps. -/
def timeline (o : Host.Observation) : List (Nat × Entry) :=
  (o.effects.map fun e => (e.step, .effect e.effect)).merge
    (o.errors.map fun e => (e.step, .error e.kind e.name e.message)) fun a b => a.1 ≤ b.1

/-- What an observation shows. -/
def shown (o : Host.Observation) : Shown :=
  { log := (timeline o).map (·.2), final := o.final, exit := o.exit }

theorem filterMap_merge_left {α β : Type} (f : α → Option β) (le : α → α → Bool) :
    ∀ xs ys : List α, (∀ y ∈ ys, f y = none) → (xs.merge ys le).filterMap f = xs.filterMap f
  | [], ys, h => by
    simp only [List.nil_merge, List.filterMap_nil]
    exact List.filterMap_eq_nil_iff.2 h
  | x :: xs, [], _ => by simp
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons]
    split
    · rw [List.filterMap_cons, List.filterMap_cons, filterMap_merge_left f le xs (y :: ys) h]
    · rw [List.filterMap_cons, h y List.mem_cons_self]
      exact filterMap_merge_left f le (x :: xs) ys fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem filterMap_merge_right {α β : Type} (f : α → Option β) (le : α → α → Bool) :
    ∀ xs ys : List α, (∀ x ∈ xs, f x = none) → (xs.merge ys le).filterMap f = ys.filterMap f
  | [], ys, _ => by simp
  | x :: xs, [], h => by
    simp only [List.merge_right, List.filterMap_nil]
    exact List.filterMap_eq_nil_iff.2 h
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons]
    split
    · rw [List.filterMap_cons, h x List.mem_cons_self]
      exact filterMap_merge_right f le xs (y :: ys) fun z hz => h z (List.mem_cons_of_mem _ hz)
    · rw [List.filterMap_cons, List.filterMap_cons, filterMap_merge_right f le (x :: xs) ys h]

/-- spec 010 FR3: `shown` keeps every effect, in order. -/
theorem shown_effects (o : Host.Observation) : (shown o).log.filterMap Entry.effect? = o.effects.map (·.effect) := by
  simp only [shown, timeline, List.filterMap_map]
  rw [filterMap_merge_left]
  · rw [List.filterMap_map]
    exact List.filterMap_eq_map (f := fun e : Host.EffectEntry => e.effect) ▸ rfl
  · intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    rfl

/-- spec 010 FR3: and every error, in order, with its kind, its name and its message. -/
theorem shown_errors (o : Host.Observation) : (shown o).log.filterMap Entry.error? = o.errors.map fun e => (e.kind, e.name, e.message) := by
  simp only [shown, timeline, List.filterMap_map]
  rw [filterMap_merge_right]
  · rw [List.filterMap_map]
    exact List.filterMap_eq_map (f := fun e : Host.ErrorReport => (e.kind, e.name, e.message)) ▸ rfl
  · intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    rfl

/-- How a run ended: the main algorithm returned, the machine stopped, or the next step needs a choice that
nobody made. -/
inductive Outcome where
  | done
  | stop (why : Stop)
  | needsChoice
  /-- Not an end: the budget of steps ran out. No run in the sense of `Machine.Runs` has it. -/
  | outOfSteps

/-- How a run ended, from its result. -/
def outcome {M : Model} {H : HostOps M} : RunResult M H → Outcome
  | .done .. => .done
  | .stop why .. => .stop why
  | .needsChoice _ => .needsChoice
  | .outOfSteps .. => .outOfSteps

/-- Whether a run that ends in this way says what the script does. Where the machine stops for any other reason, the model gives up: the page doesn't know
what the script asks for, a step of the standard has no meaning in the model, an assertion of the standard is false, or a limit is reached for which
the language has no error. Nothing is known about such a run, so it is the same as no other (spec 010 FR9). -/
def Outcome.known : Outcome → Bool
  | .done | .needsChoice | .stop .invalidChoice => true
  | .stop _ | .outOfSteps => false

/-- The configuration that a run ended in, or that its budget brought it to. -/
def last {M : Model} {H : HostOps M} : RunResult M H → Config M H
  | .done _ c _ => c
  | .stop _ c _ => c
  | .needsChoice c => c
  | .outOfSteps c _ => c

/-! ## Script runs -/

/-- How a host runs the text of a script (spec 010 FR2): the lowered program with the host's
algorithms linked in, the host's operations, the configuration from which a script of a text (in
UTF-16 code units) runs, and what the host shows of a configuration. How the run ended is not in that: `Outcome` says it. -/
structure ScriptRun (M : Model) where
  P : Program
  H : HostOps M
  start : List Nat → Config M H
  observe : Config M H → Host.Observation

namespace ScriptRun

variable {M : Model} (S : ScriptRun M)

/-- The run from `c` with the choices `cs` ends in the way `how`, and shows `o` (spec 010 FR4). It also ends when
the choices are used up. So what can be seen whenever the environment is about to do something is compared, and
finite lists of choices say all there is to say about endless ones. -/
def Ends (c : Config M S.H) (cs : List S.H.Choice) (how : Outcome) (o : Shown) : Prop :=
  ∃ r, Runs S.P S.H c cs r ∧ outcome r = how ∧ shown (S.observe (last r)) = o

/-- The run from `c` with the choices `cs` never ends: every budget runs out. -/
def Forever (c : Config M S.H) (cs : List S.H.Choice) : Prop :=
  ∀ n, ∃ c' rest, run n S.P S.H c cs = .outOfSteps c' rest

/-- What the run from `c` with `cs` has logged after `n` steps. -/
def logAfter (c : Config M S.H) (cs : List S.H.Choice) (n : Nat) : List Entry :=
  (shown (S.observe (last (run n S.P S.H c cs)))).log

/-- Two configurations behave the same (spec 010 FR4): for every list of choices, a run from one ends in
some way with an observation exactly when a run from the other ends in the same way with the same one; one
runs for ever exactly when the other does, and then whatever the one logs, the other logs too, in the same
order. -/
structure SameBehavior (c₁ c₂ : Config M S.H) : Prop where
  ends : ∀ cs how o, S.Ends c₁ cs how o ↔ S.Ends c₂ cs how o
  forever : ∀ cs, S.Forever c₁ cs ↔ S.Forever c₂ cs
  log₁ : ∀ cs, S.Forever c₁ cs → ∀ n, ∃ m, S.logAfter c₁ cs n <+: S.logAfter c₂ cs m
  log₂ : ∀ cs, S.Forever c₂ cs → ∀ n, ∃ m, S.logAfter c₂ cs n <+: S.logAfter c₁ cs m

/-- No run from `c` ends because the model gives up, whatever the choices are. -/
def Known (c : Config M S.H) : Prop := ∀ cs how o, S.Ends c cs how o → how.known = true

/-- Two configurations can stand for each other: they behave the same, and no run from either ends because the model gives up. -/
structure Interchangeable (c₁ c₂ : Config M S.H) : Prop where
  same : S.SameBehavior c₁ c₂
  known : S.Known c₁

variable {S}

/-- spec 010 FR4: a configuration and a list of choices have one end at most. -/
theorem Ends.unique {c : Config M S.H} {cs : List S.H.Choice} {how how' : Outcome} {o o' : Shown}
    (h : S.Ends c cs how o) (h' : S.Ends c cs how' o') : how = how' ∧ o = o' := by
  obtain ⟨r, hr, rfl, rfl⟩ := h
  obtain ⟨r', hr', rfl, rfl⟩ := h'
  cases Run.deterministic hr hr'
  exact ⟨rfl, rfl⟩

namespace SameBehavior

theorem refl (c : Config M S.H) : S.SameBehavior c c where
  ends _ _ _ := Iff.rfl
  forever _ := Iff.rfl
  log₁ _ _ n := ⟨n, List.prefix_refl _⟩
  log₂ _ _ n := ⟨n, List.prefix_refl _⟩

theorem symm {c₁ c₂ : Config M S.H} (h : S.SameBehavior c₁ c₂) : S.SameBehavior c₂ c₁ where
  ends cs how o := (h.ends cs how o).symm
  forever cs := (h.forever cs).symm
  log₁ := h.log₂
  log₂ := h.log₁

theorem trans {c₁ c₂ c₃ : Config M S.H} (h₁ : S.SameBehavior c₁ c₂) (h₂ : S.SameBehavior c₂ c₃) :
    S.SameBehavior c₁ c₃ where
  ends cs how o := (h₁.ends cs how o).trans (h₂.ends cs how o)
  forever cs := (h₁.forever cs).trans (h₂.forever cs)
  log₁ cs hf n := by
    obtain ⟨m, hm⟩ := h₁.log₁ cs hf n
    obtain ⟨k, hk⟩ := h₂.log₁ cs ((h₁.forever cs).mp hf) m
    exact ⟨k, hm.trans hk⟩
  log₂ cs hf n := by
    obtain ⟨m, hm⟩ := h₂.log₂ cs hf n
    obtain ⟨k, hk⟩ := h₁.log₂ cs ((h₂.forever cs).mpr hf) m
    exact ⟨k, hm.trans hk⟩

end SameBehavior

namespace Interchangeable

theorem known₂ {c₁ c₂ : Config M S.H} (h : S.Interchangeable c₁ c₂) : S.Known c₂ := fun cs how o he => h.known cs how o ((h.same.ends cs how o).mpr he)

theorem symm {c₁ c₂ : Config M S.H} (h : S.Interchangeable c₁ c₂) : S.Interchangeable c₂ c₁ := ⟨h.same.symm, h.known₂⟩

theorem trans {c₁ c₂ c₃ : Config M S.H} (h₁ : S.Interchangeable c₁ c₂) (h₂ : S.Interchangeable c₂ c₃) : S.Interchangeable c₁ c₃ :=
  ⟨h₁.same.trans h₂.same, h₁.known⟩

end Interchangeable

end ScriptRun

end Minify
