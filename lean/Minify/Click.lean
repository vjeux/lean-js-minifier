import Minify.Pages
import Minify.Run.ClickHost

/-!
# Minifying a script for the page with a button

The theorem is about any number of clicks (spec 001 FR2, spec 010 FR7).
-/

namespace Minify.Click

open Facts (Source)

/-- The page in the engine of each browser. What its host keeps has no addresses in it. -/
def pages : Pages where
  watch p hp := watch p hp (program p).plain rfl
  copies _ _ :=
    { refs := fun _ => [], moved := fun _ s => { s with log := [] }, rest := fun s => mixHash (hash s.causes) (hash s.current)
      taken := fun s => { causes := s.ledger.causes, current := s.ledger.current } }
  quick := .button 8
  event _ _ _ := .userEvent (.click "button")

/-- Two scripts can stand for each other on the page with a button: in the engine of each browser and however often the visitor clicks they show the same,
in the same order, and no run of either ends because the model gives up. -/
def Same (src out : Source) : Prop :=
  ∀ p ∈ Page.browsers, (page p).Interchangeable ((page p).start src) ((page p).start out)

/-- The minifier for this page. -/
def minify (src : Source) (work : Search.Work := {}) : Source := pages.minify src work

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on this page, however often the visitor clicks. -/
theorem minify_correct (src : Source) (work : Search.Work := {}) : minify src work = src ∨ Same src (minify src work) := pages.minify_correct src work

end Minify.Click
