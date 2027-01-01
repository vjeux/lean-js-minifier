import EcmaEngine.NumberCorrect
import Facts.Terms
import Facts.Text

/-!
# What algorithms of the standard return for unknown arguments

A `Summary` says what an algorithm returns, so that a run with unknowns doesn't have to go through its steps, where it would have to know which value it has. It is `Right`
about a program when the steps of that program return this for all values that the unknowns can have, and leave nothing behind but new Lists (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine
open EcmaEngine.ShortcutCorrect (EndsIn)
open EcmaEngine.ShortcutCorrect.Numbers (HasNumbers)

variable {M : Model}

/-- What an algorithm returns for some arguments, if that is known. -/
structure Summary (M : Model) where
  alg : AlgId
  value : Knowledge M.toSorts → List (Value M) → Option (Value M)

/-- The steps of the program return what the summary says. -/
def Summary.Right (s : Summary M) (P : Machine.Program) : Prop :=
  ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K → ∀ {vs : List (Value M)} {v : Value M}, s.value K vs = some v →
    ∀ (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store), EndsIn P H cx ag σ s.alg (vs.map F.val) fun w τ => w = F.val v ∧ Adds σ τ

/-- Number::add (§6.1.6.1.7), when one of the Numbers is unknown. -/
def Summary.sum : Summary M where
  alg := n%"Number::add"
  value K vs := match vs with
    | [v, w] => match K.clear v && K.clear w, K.shapeOf v, K.shapeOf w with
      | false, some .number, some .number => K.make .sum [v, w]
      | _, _, _ => none
    | _ => none

theorem Summary.sum_right {P : Machine.Program} (has : HasNumbers P) : (Summary.sum (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.sum] at h
  split at h
  · next a b =>
    split at h
    · next ha hb =>
      have ha := shapeOf_has hF ha
      have hb := shapeOf_has hF hb
      have made := fun w => hF.made _ _ _ w h
      simp only [List.map_cons, List.map_nil] at made ⊢
      revert ha hb made
      generalize F.val a = x, F.val b = y
      intro ha hb made
      cases ha with
      | number x => cases hb with
        | number y =>
          have made := made _ rfl
          exact (EcmaEngine.ShortcutCorrect.Numbers.sum has x y).imp fun w τ ⟨e, e'⟩ => ⟨e.trans made.symm, e' ▸ .none⟩
    · cases h
  · cases h

/-- ToString (§7.1.17) of an unknown Number. -/
def Summary.text : Summary M where
  alg := n%"ToString"
  value K vs := match vs with
    | [.sym r] => match K.shape r with
      | some .number => (K.make .text [.sym r]).map Val.normal
      | _ => none
    | _ => none

theorem Summary.text_right {P : Machine.Program} (has : HasNumbers P) (room : 100 ≤ M.limits.stringLength) : (Summary.text (M := M)).Right P := by
  intro F K hF vs v h H cx ag σ
  simp only [Summary.text] at h
  split at h
  · next r =>
    split at h
    · next hr =>
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      have hx := hF.val_has (v := .sym r) hr
      have made := fun w => hF.made _ _ _ w ht
      simp only [List.map_cons, List.map_nil] at made ⊢
      revert hx made
      generalize F.val (.sym r) = x
      intro hx made
      cases hx with
      | number x =>
        have made := made _ rfl
        refine (string_of_number has.keys room x).imp fun w τ ⟨e, adds⟩ => ⟨?_, adds⟩
        rw [e]
        show _ = Val.normal (F.val t)
        rw [made]
    · cases h
  · cases h

/-- What a list of summaries says. -/
def summarized (ss : List (Summary M)) (K : Knowledge M.toSorts) (a : AlgId) (vs : List (Value M)) : Option (Value M) :=
  match ss with
  | [] => none
  | s :: ss => match Nat.beq s.alg a with
    | true => s.value K vs
    | false => summarized ss K a vs

theorem summarized_right {P : Machine.Program} : ∀ {ss : List (Summary M)}, (∀ s ∈ ss, s.Right P) → ∀ {F : Filling M.toSorts} {K : Knowledge M.toSorts}, F.Knows K →
    ∀ {a : AlgId} {vs : List (Value M)} {v : Value M}, summarized ss K a vs = some v → ∀ (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store),
      EndsIn P H cx ag σ a (vs.map F.val) fun w τ => w = F.val v ∧ Adds σ τ
  | [], _, _, _, _, _, _, _, h, _, _, _, _ => by cases h
  | s :: ss, hs, F, K, hF, a, vs, v, h, H, cx, ag, σ => by
    unfold summarized at h
    split at h
    · next e => obtain rfl := Nat.eq_of_beq_eq_true e; exact hs s List.mem_cons_self hF h H cx ag σ
    · exact summarized_right (fun s hm => hs s (List.mem_cons_of_mem _ hm)) hF h H cx ag σ

end Facts
