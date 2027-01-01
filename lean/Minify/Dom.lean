import Minify.Pages
import Minify.Run.DomHost

/-!
# Minifying a script for a page on lean-web's DOM

The theorem is about a page with a window, a document and a small tree in it, whose visitor clicks any element, however often (spec 001 FR2, spec 010 FR2, FR7).
-/

namespace Minify.Dom

open Facts (Source)

/-- The page in the engine of each browser. While it waits, what its host keeps has the address of the document in it and no other. -/
def pages : Pages where
  watch p hp := watch p hp (made p) rfl
  copies _ _ :=
    { refs := fun s => s.document.toList
      moved := fun f s => { s with document := s.document.map f, ledger := { s.ledger with effects := [], errors := [] } }
      rest := fun s => mixHash (mixHash (hash s.clock) (hash s.made)) (mixHash (hash s.ledger.causes) (hash s.ledger.current))
      taken := fun s => { s with ledger := { s.ledger with effects := [], errors := [] } } }
  quick := .button 8
  -- On one of the two elements after the other.
  event _ _ i := .userEvent (.click (toString (i % 2)))

/-- Two scripts can stand for each other on this page: in the engine of each browser, whatever the visitor clicks and however often, the document looks the same and the same errors
are reported, and no run of either ends because the model gives up. -/
def Same (src out : Source) : Prop :=
  ∀ p ∈ Page.browsers, (scriptRun (made p)).Interchangeable ((scriptRun (made p)).start src) ((scriptRun (made p)).start out)

/-- The minifier for this page. -/
def minify (src : Source) (work : Search.Work := {}) : Source := pages.minify src work

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on this page, whatever the visitor clicks and however often. -/
theorem minify_correct (src : Source) (work : Search.Work := {}) : minify src work = src ∨ Same src (minify src work) := pages.minify_correct src work

end Minify.Dom
