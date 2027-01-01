import Facts.Pages.Waits
import Minify.Pages

/-!
# Minifying a script for the page with a button

The theorem is about any number of clicks (spec 001 FR2, lean-web-facts spec 010 FR7).
-/

namespace Minify.Click

open Facts (Source)

def pages : Pages where
  toPages := Facts.Click.pages
  quick := .button 8
  event _ _ _ := Host.Choice.userEvent (.click "button")

/-- The minifier for this page. -/
def minify (src : Source) (work : Search.Work := {}) : Source := pages.minify src work

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on this page, however often the visitor clicks. -/
theorem minify_correct (src : Source) (work : Search.Work := {}) : minify src work = src ∨ Facts.Click.Same src (minify src work) := pages.minify_correct src work

end Minify.Click
