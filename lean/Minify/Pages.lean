import Minify.Minify

/-!
# Minifying a script for a page that waits for its visitor

`Pages.minify` lets the search look for a short script that the check says yes to, in the engine of each browser (lean-web-facts spec 030 FR13). Its theorem is about everything that the
visitor can do, however often (spec 001 FR2).
-/

namespace Minify

open Facts

/-- A page that waits for its visitor, and how the quick evaluator of the search shows it to a script. -/
structure Pages extends Facts.Pages where
  quick : Search.Quick.Page
  /-- What the visitor does, one after the other, when the work of a script is counted. -/
  event : ∀ p hp, Nat → (watch p hp).page.H.Choice

namespace Pages

/-- How many steps a script takes until the page waits, and after each of so many events, in the engine of the first browser. -/
def stepsOf (W : Pages) (budget events : Nat) : Source → List Nat :=
  have h : .v8 ∈ Page.browsers := by decide
  Search.stepsOf (W.watch .v8 h).page budget (W.event .v8 h) events

/-- The minifier for a page. When the page never waits with the script, nothing is tried. `work` says how much the output may do. -/
def minify (W : Pages) (src : Source) (work : Search.Work := {}) : Source :=
  let events := Search.eventsFor W.quick src
  let given := work.count (W.stepsOf (budgetFor src) events) src
  let loaded := W.loadAll src
  match loaded.all fun l => l.waiting.isSome with
  | true =>
    let is (out : Source) : Bool :=
      let own := work.count (W.stepsOf (budgetFor src) events) out
      Facts.Pages.agrees loaded out && work.allows given own
    -- Only a page that ends is looked at by its parts.
    (Search.best W.quick (fun _ => ()) (fun _ => is) () none src work).val
  | false => src

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on the page, whatever the visitor does and however often. -/
theorem minify_correct (W : Pages) (src : Source) (work : Search.Work := {}) : W.minify src work = src ∨ W.Same src (W.minify src work) := by
  unfold minify
  simp only
  split
  · exact (Search.best W.quick _ _ () none src work).property.imp id fun h => Facts.Pages.agrees_sound (Bool.and_eq_true_iff.1 h).1
  · exact .inl rfl

end Pages

end Minify
