import Minify.Run.Together
import Minify.Unknown.Compose

/-!
# Following a run from one choice to the next

`follow` runs a configuration until it needs a choice, by steps that have a proof. Whatever it finds is so of every configuration that differs from
that one in addresses alone (spec 020 FR2), so one run on a small copy of a page's state says what all pages in that state do.
-/

namespace Minify

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {HR : Nat → Nat → H.State → H.State → Prop}
  {P : Machine.Program} {ok : AlgId → List (Value M) → Bool}

/-- Where the run needs a choice, if it comes there within the budget and by proved steps. -/
def follow (P : Machine.Program) (H : HostOps M) (ok : AlgId → List (Value M) → Bool) : (budget : Nat) → Config M H → Option (Config M H)
  | 0, _ => none
  | n + 1, c => match proven P ok c with
    | true => match plainStep P H c with
      | .next c' => follow P H ok n c'
      | .needs _ _ => some c
      | .done _ _ => none
      | .stop _ _ => none
    | false => none

/-- A configuration at which the run needs a choice, by a step that has a proof. -/
structure Waits (P : Machine.Program) (H : HostOps M) (ok : AlgId → List (Value M) → Bool) (w : Config M H) (f : H.Choice → Option (Config M H)) : Prop where
  proven : proven P ok w = true
  needs : ∃ x, plainStep P H w = .needs x f

theorem follow_waits : ∀ {n : Nat} {c w : Config M H}, follow P H ok n c = some w → ∃ f, Waits P H ok w f
  | 0, _, _, h => by cases h
  | n + 1, c, w, h => by
    unfold follow at h
    split at h
    · next hp =>
      split at h
      · exact follow_waits h
      · next hs => cases h; exact ⟨_, hp, _, hs⟩
      · cases h
      · cases h
    · cases h

theorem follow_sound (hP : Plain P) (hs : Fills M F R) (hF : F.Pure) (hH : HostGoes H F R HR ok) (hk : Lasts HR) :
    ∀ {n : Nat} {c w d : Config M H}, follow P H ok n c = some w → Under F R HR c d → ∃ w', Comes P H d w' ∧ Under F R HR w w'
  | 0, _, _, _, h, _ => by cases h
  | n + 1, c, w, d, h, hu => by
    unfold follow at h
    split at h
    · next hp =>
      have hg := plainStep_goes hP hs hF hH hk hp hu
      split at h
      · next hc =>
        obtain ⟨d', hd, hu⟩ := hg.next _ hc
        obtain ⟨w', hw, hu⟩ := follow_sound hP hs hF hH hk h hu
        exact ⟨w', .next (step_next hd) hw, hu⟩
      · cases h; exact ⟨d, .here, hu⟩
      · cases h
      · cases h
    · cases h

/-- What waits for a choice under other addresses waits there, too, and goes on alike with each choice. -/
theorem Waits.under (hP : Plain P) (hs : Fills M F R) (hF : F.Pure) (hH : HostGoes H F R HR ok) (hk : Lasts HR) {w w' : Config M H}
    {f : H.Choice → Option (Config M H)} (h : Waits P H ok w f) (hu : Under F R HR w w') :
    ∃ f', step P H w' = .needs w' f' ∧ ∀ ch, (f ch = none ∧ f' ch = none) ∨ ∃ c d, f ch = some c ∧ f' ch = some d ∧ Under F R HR c d := by
  obtain ⟨hp, x, hn⟩ := h
  obtain ⟨y, f', hd, hc⟩ := (plainStep_goes hP hs hF hH hk hp hu).needs _ _ hn
  have hw := step_needs hd
  obtain rfl := needs_config hw
  exact ⟨f', hw, hc⟩

/-- The operations that `ok` allows ask for these choices alone. -/
def AsksFor (H : HostOps M) (ok : AlgId → List (Value M) → Bool) (choices : List H.Choice) : Prop :=
  ∀ {a : AlgId} {args : List (Value M)} {k : Nat} {σ : M.Store} {s : H.State} {g : H.Choice → Option (Value M × M.Store × H.State)} {ch : H.Choice}
    {x : Value M × M.Store × H.State}, ok a args = true → H.op a args k σ s = .choose g → g ch = some x → ch ∈ choices

/-- A step that has a proof calls only what `ok` allows of the host. -/
theorem ok_of_proven {w : Config M H} {alg : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {p : Notation.StepPath} {d : Nat} {f : Callee}
    {args : List Exp} {vs : List (Value M)} {σ : M.Store} {t : Target M} (hp : proven P ok w = true) (i : Runs1 P w alg pc L dst fs p (.call d f args))
    (h : evalArgs (Machine.env P w fs) L args w.store = .ok vs σ) (ht : resolve (Machine.env P w fs) σ f vs = .ok t) (hd : P.def? t.alg = some .host) :
    ok t.alg t.args = true := by
  obtain ⟨frames, cx, ag, σ₀, h₀, k⟩ := w
  obtain ⟨hf, hl⟩ := i
  simp only at hf
  subst hf
  simp only [proven, hl, Bool.and_eq_true] at hp
  have := hp.2
  simp only [instrOk] at this
  rw [show evalArgs ⟨P, fs, cx, ag⟩ L args σ₀ = .ok vs σ from h] at this
  simp only [callOk] at this
  rw [show resolve ⟨P, fs, cx, ag⟩ σ f vs = .ok t from ht] at this
  simp only [hostOk] at this
  rwa [show (⟨P, fs, cx, ag⟩ : Env M).prog.def? t.alg = some .host from hd] at this

theorem Waits.only {choices : List H.Choice} (ha : AsksFor H ok choices) {w c : Config M H} {f : H.Choice → Option (Config M H)} (h : Waits P H ok w f)
    {ch : H.Choice} (hc : f ch = some c) : ch ∈ choices := by
  obtain ⟨hp, x, hn⟩ := h
  cases Step_of_needs (step_needs hn) hc with
  | hostChoice i he _ ht hd ho hx => exact ha (ok_of_proven hp i he ht hd) ho hx

end Minify
