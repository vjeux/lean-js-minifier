import Minify.Semantics.Behavior

/-!
# Two runs that end

A script that takes nothing from outside has one run. When that run ends, everything there is to know of its behavior is what it shows, and running
two scripts to their ends decides whether they behave the same (spec 030 FR12). The check does not ask how one script was made from the other,
so any rewrite can pass it: other names for variables and for properties, code that is gone, or nothing but the output that the script computed.
-/

namespace Minify

open Ecma Ecma.Machine

section
variable {M : Model} {P : Program} {H : HostOps M}

/-- A run that returned without a choice returns in the same way whatever choices there are, and leaves them all. -/
theorem done_for_all {c c' : Config M H} {v : Value M} {rest : List H.Choice} (h : Runs P H c [] (.done v c' rest)) (cs : List H.Choice) :
    Runs P H c cs (.done v c' cs) := by
  generalize h₀ : ([] : List H.Choice) = none_ at h
  generalize hr : RunResult.done v c' rest = r at h
  induction h with
  | next hs _ ih => exact .next hs (ih h₀ hr)
  | choice => cases h₀
  | done hs => cases hr; exact .done hs
  | stop => cases hr
  | needsChoice => cases hr
  | invalidChoice => cases hr

end

namespace ScriptRun

variable {M : Model} (S : ScriptRun M)

/-- What the run from `c` shows, when it returns within a budget of steps and asks for no choice. -/
def finish (budget : Nat) (c : Config M S.H) : Option Shown :=
  match run budget S.P S.H c [] with
  | .done _ c' _ => some (shown (S.observe c'))
  | _ => none

/-- Whether the runs from two configurations both return within a budget, ask for no choice and show the same. -/
def sameRun (budget : Nat) (c₁ c₂ : Config M S.H) : Bool :=
  match S.finish budget c₁, S.finish budget c₂ with
  | some a, some b => decide (a = b)
  | _, _ => false

variable {S}

theorem finish_spec {budget : Nat} {c : Config M S.H} {o : Shown} (h : S.finish budget c = some o) :
    ∃ v c', (∀ cs, Runs S.P S.H c cs (.done v c' cs)) ∧ shown (S.observe c') = o := by
  unfold finish at h
  split at h
  · next v c' rest hr =>
    cases h
    exact ⟨v, c', done_for_all (run_spec hr rfl), rfl⟩
  · cases h

/-- A run that ends is not one that goes on for ever. -/
theorem not_forever {c : Config M S.H} {cs : List S.H.Choice} {r : RunResult M S.H} (h : Runs S.P S.H c cs r) : ¬S.Forever c cs := by
  intro hf
  obtain ⟨n, hn, he⟩ := run_complete h
  obtain ⟨c', rest, ho⟩ := hf n
  rw [ho] at hn
  subst hn
  cases he

/-- spec 030 FR12: what the check says yes to behaves the same, for every list of choices, and no run ends because the model gives up. -/
theorem sameRun_sound {budget : Nat} {c₁ c₂ : Config M S.H} (h : S.sameRun budget c₁ c₂ = true) : S.Interchangeable c₁ c₂ := by
  unfold sameRun at h
  split at h
  · next a b ha hb =>
    obtain rfl := of_decide_eq_true h
    obtain ⟨v₁, d₁, h₁, e₁⟩ := finish_spec ha
    obtain ⟨v₂, d₂, h₂, e₂⟩ := finish_spec hb
    have ends {c d : Config M S.H} {v : Value M} (hc : ∀ cs, Runs S.P S.H c cs (.done v d cs)) (cs : List S.H.Choice) (how : Outcome) (o : Shown) :
        S.Ends c cs how o ↔ Outcome.done = how ∧ shown (S.observe d) = o := by
      constructor
      · rintro ⟨r, hr, hh, ho⟩
        cases Run.deterministic hr (hc cs)
        exact ⟨hh, ho⟩
      · rintro ⟨hh, ho⟩
        exact ⟨_, hc cs, hh, ho⟩
    exact {
      same := {
        ends := fun cs how o => by rw [ends h₁, ends h₂, e₁, e₂]
        forever := fun cs => iff_of_false (not_forever (h₁ cs)) (not_forever (h₂ cs))
        log₁ := fun cs hf => absurd hf (not_forever (h₁ cs))
        log₂ := fun cs hf => absurd hf (not_forever (h₂ cs)) }
      known := fun cs how o he => by rw [← ((ends h₁ cs how o).1 he).1]; rfl }
  · cases h

end ScriptRun

end Minify
