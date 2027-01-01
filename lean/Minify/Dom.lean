import Facts.Pages.Waits
import Minify.Pages

/-!
# Minifying a script for a page on lean-web's DOM

The theorem is about a page with a window, a document and a small tree in it, whose visitor clicks any element, however often (spec 001 FR2, lean-web-facts spec 010 FR2, FR7).
-/

namespace Minify.Dom

open Facts (Source)

def pages : Pages where
  toPages := Facts.Dom.pages
  quick := .button 8
  -- On one of the two elements after the other.
  event _ _ i := Host.Choice.userEvent (.click (toString (i % 2)))

/-- The minifier for this page. -/
def minify (src : Source) (work : Search.Work := {}) : Source := pages.minify src work

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on this page, whatever the visitor clicks and however often. -/
theorem minify_correct (src : Source) (work : Search.Work := {}) : minify src work = src ∨ Facts.Dom.Same src (minify src work) := pages.minify_correct src work

end Minify.Dom
