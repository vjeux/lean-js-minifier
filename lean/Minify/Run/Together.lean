import Minify.Semantics.Behavior
import Facts.Comes
import Minify.Run.Same

/-!
# Two runs that stay together

A page that waits for its visitor never ends, and finite lists of choices say all there is to say about it (spec 010 FR4). So two configurations can
stand for each other when for every such list both runs end, in the same way and showing the same. `InStep` is how that is proved without looking at
each list: a relation that holds again whenever both runs wait for the next choice (spec 010 FR7).
-/

namespace Minify

open Ecma Ecma.Machine Facts

namespace ScriptRun

variable {M : Model} (S : ScriptRun M)

/-- For every list of choices both runs end, in the same way and showing the same, and not because the model gives up. -/
def Together (c d : Config M S.H) : Prop := ∀ cs, ∃ how o, S.Ends c cs how o ∧ S.Ends d cs how o ∧ how.known = true

variable {S}

theorem Together.interchangeable {c d : Config M S.H} (h : S.Together c d) : S.Interchangeable c d where
  same := {
    ends := fun cs how o => by
      obtain ⟨how', o', hc, hd, -⟩ := h cs
      constructor
      · intro he; obtain ⟨rfl, rfl⟩ := he.unique hc; exact hd
      · intro he; obtain ⟨rfl, rfl⟩ := he.unique hd; exact hc
    forever := fun cs => by
      obtain ⟨_, _, ⟨_, hc, -, -⟩, ⟨_, hd, -, -⟩, -⟩ := h cs
      exact iff_of_false (not_forever hc) (not_forever hd)
    log₁ := fun cs hf => by
      obtain ⟨_, _, ⟨_, hc, -, -⟩, -, -⟩ := h cs
      exact absurd hf (not_forever hc)
    log₂ := fun cs hf => by
      obtain ⟨_, _, -, ⟨_, hd, -, -⟩, -⟩ := h cs
      exact absurd hf (not_forever hd) }
  known := fun cs how o he => by
    obtain ⟨how', o', hc, -, hk⟩ := h cs
    obtain ⟨rfl, rfl⟩ := he.unique hc
    exact hk

/-- What comes before without a choice changes nothing. -/
theorem Together.before {c c' d d' : Config M S.H} (hc : Comes S.P S.H c c') (hd : Comes S.P S.H d d') (h : S.Together c' d') : S.Together c d := by
  intro cs
  obtain ⟨how, o, ⟨r, h₁, e₁, o₁⟩, ⟨r', h₂, e₂, o₂⟩, hk⟩ := h cs
  exact ⟨how, o, ⟨r, hc.runs h₁, e₁, o₁⟩, ⟨r', hd.runs h₂, e₂, o₂⟩, hk⟩

/-- A relation that holds again after each choice: from two configurations of it both runs come to a place where they wait for a choice and show the
same, and each choice is either allowed in neither or leads to two configurations of it. -/
def InStep (S : ScriptRun M) (T : Config M S.H → Config M S.H → Prop) : Prop :=
  ∀ c d, T c d → ∃ w f w' f', Comes S.P S.H c w ∧ step S.P S.H w = .needs w f ∧ Comes S.P S.H d w' ∧ step S.P S.H w' = .needs w' f' ∧
    shown (S.observe w) = shown (S.observe w') ∧
    ∀ ch, (f ch = none ∧ f' ch = none) ∨ ∃ c' d', f ch = some c' ∧ f' ch = some d' ∧ T c' d'

/-- spec 010 FR7: two runs in step can stand for each other, however many choices there are. -/
theorem InStep.together {T : Config M S.H → Config M S.H → Prop} (hT : S.InStep T) : ∀ {c d : Config M S.H}, T c d → S.Together c d := by
  intro c d h cs
  induction cs generalizing c d with
  | nil =>
    obtain ⟨w, f, w', f', hc, hw, hd, hw', ho, -⟩ := hT c d h
    exact ⟨.needsChoice, _, ⟨_, hc.runs (.needsChoice hw), rfl, rfl⟩, ⟨_, hd.runs (.needsChoice hw'), rfl, ho.symm⟩, rfl⟩
  | cons ch cs ih =>
    obtain ⟨w, f, w', f', hc, hw, hd, hw', ho, hn⟩ := hT c d h
    rcases hn ch with ⟨h₁, h₂⟩ | ⟨c', d', h₁, h₂, ht⟩
    · exact ⟨.stop .invalidChoice, _, ⟨_, hc.runs (.invalidChoice hw h₁), rfl, rfl⟩, ⟨_, hd.runs (.invalidChoice hw' h₂), rfl, ho.symm⟩, rfl⟩
    · obtain ⟨how, o, ⟨r, hr, e, eo⟩, ⟨r', hr', e', eo'⟩, hk⟩ := ih ht
      exact ⟨how, o, ⟨r, hc.runs (.choice (Step_of_needs hw h₁) hr), e, eo⟩, ⟨r', hd.runs (.choice (Step_of_needs hw' h₂) hr'), e', eo'⟩, hk⟩

end ScriptRun

end Minify
