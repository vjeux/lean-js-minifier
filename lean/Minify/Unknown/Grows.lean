import Minify.Unknown.Store

/-!
# A store that only got more

What an algorithm makes for itself and leaves behind is garbage. `Grows σ τ` says that `τ` has all that `σ` has, unchanged and where it was, and maybe
more after it (spec 020 FR1).
-/

namespace Minify.Exact

open Ecma Ecma.Machine EcmaEngine

structure Grows (σ τ : Store) : Prop where
  size : σ.size ≤ τ.size
  same : ∀ r : Nat, r < σ.size → τ.cell? r = σ.cell? r

theorem Grows.refl (σ : Store) : Grows σ σ := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Grows.trans {σ τ υ : Store} (h : Grows σ τ) (h' : Grows τ υ) : Grows σ υ :=
  ⟨Nat.le_trans h.size h'.size, fun r hr => (h'.same r (Nat.lt_of_lt_of_le hr h.size)).trans (h.same r hr)⟩

theorem Grows.add (σ : Store) (c : Cell) : Grows σ (σ.add c).2 := by
  refine ⟨Nat.le_succ _, fun r hr => ?_⟩
  rw [Store.cell?_add, ite_eq_right (Nat.ne_of_lt hr)]

/-- A change of what is new changes nothing of what was there. -/
theorem Grows.change {σ τ : Store} (h : Grows σ τ) (f : Cell → Cell) {r : Nat} (hr : σ.size ≤ r) : Grows σ (τ.change f r) := by
  refine ⟨h.size, fun s hs => ?_⟩
  rw [Store.cell?_change, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hs hr))]
  exact h.same s hs

variable (p : Profile) (answers : Answers)

/-- A new List changes nothing that was there. -/
theorem newList_grows (σ : (withAnswers p answers).Store) (vs : List (Value (withAnswers p answers))) :
    ∃ r τ, Prim.newList vs σ = .ok (.list r) τ ∧ Grows σ τ :=
  ⟨_, _, rfl, (Grows.add σ _).change _ (Nat.le_refl _)⟩

end Minify.Exact
