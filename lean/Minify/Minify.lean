import Minify.Run.Page
import Minify.Search.Best
import Minify.Search.Work

/-!
# The minifier and its theorem

`minify` lets the search look for a short script that the check says yes to (spec 001 FR2, FR5). The search is not trusted, so the theorem doesn't mention it:
whatever `minify` returns is its input, or was proved to behave as it does.

The theorem is about the page of `Minify.Page`, which has a script and `print` and gets nothing from outside. The check needs a run that ends and
asks for nothing. For any other script `minify` returns its input.
-/

namespace Minify

open Facts (Source)

/-- How many steps of the standard a run may take. No proof looks at the number. -/
@[irreducible] def budget : Nat := 100000000

/-- The same for a script of some length, and for its shorter forms: a longer one has more to do. -/
@[irreducible] def budgetFor (src : Source) : Nat := budget + 10000 * src.length

/-- How many steps a script takes on that page, in the engine of the first browser. -/
def stepsOf (budget : Nat) : Source → List Nat := Search.stepsOf (Page.page .v8) budget (fun _ => .userEvent (.click "")) 0

/-- The minifier. The script itself runs once. When one of its runs doesn't end, or asks for a choice, nothing is tried. `work` says how much the output may do. -/
def minify (src : Source) (work : Search.Work := {}) : Source :=
  let given := work.count (stepsOf (budgetFor src)) src
  let seen := Page.results (budgetFor src) src
  match seen.all Option.isSome with
  | true =>
    let is (out : Source) : Bool :=
      let own := work.count (stepsOf (budgetFor src)) out
      Page.agree seen (Page.results (budgetFor src) out) && work.allows given own
    (Search.best .print is (seen.headD none) src work).val
  | false => src

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on that page: in the engine of each browser and for every list of choices
the output shows what the input shows, in the same order, and ends in the same way, and no run of either ends because the model gives up. -/
theorem minify_correct (src : Source) (work : Search.Work := {}) : minify src work = src ∨ Page.Same src (minify src work) := by
  unfold minify
  simp only
  split
  · exact (Search.best .print _ ((Page.results (budgetFor src) src).headD none) src work).property.imp id fun h => Page.check_sound (Bool.and_eq_true_iff.1 h).1
  · exact .inl rfl

end Minify
