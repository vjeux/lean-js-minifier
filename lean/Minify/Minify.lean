import Minify.Run.Page
import Minify.Search.Compute
import Minify.Search.Rename

/-!
# The minifier and its theorem

`minify` tries what the search proposes, the shortest first, and takes the first script that the check says yes to (spec 001 FR2, FR5). The search is
not trusted, so the theorem doesn't mention it: whatever `minify` returns is its input, or was proved to behave as it does.

The theorem is about the page of `Minify.Page`, which has a script and `print` and gets nothing from outside. The check needs a run that ends and
asks for nothing. For any other script `minify` returns its input.
-/

namespace Minify

/-- How many steps of the standard a run may take. No proof looks at the number. -/
@[irreducible] def budget : Nat := 100000000

/-- What the search proposes for a script that shows `shown`. -/
def proposals (src : Source) (shown : Option Shown) : List Source :=
  let renamed := match Syntax.parseScript src with
    | .ok tree => [Search.rename src tree true true, Search.rename src tree true false, Syntax.printTokens src tree]
    | .error _ => []
  (Search.computed shown).toList ++ renamed

/-- Those that are shorter than the script, the shortest first. -/
def shorter (src : Source) (shown : Option Shown) : List Source :=
  ((proposals src shown).filter fun out => Nat.blt out.length src.length).mergeSort fun a b => Nat.ble a.length b.length

/-- The first of some scripts that `is` says yes to, or `src`. -/
def firstOf (is : Source → Bool) (src : Source) : List Source → Source
  | [] => src
  | out :: outs => match is out with
    | true => out
    | false => firstOf is src outs

theorem firstOf_spec {is : Source → Bool} {src : Source} : ∀ outs : List Source, firstOf is src outs = src ∨ is (firstOf is src outs) = true
  | [] => .inl rfl
  | out :: outs => by
    unfold firstOf
    split
    · next h => exact .inr h
    · exact firstOf_spec outs

/-- The minifier. The script itself runs once. When one of its runs doesn't end, or asks for a choice, nothing is tried. -/
def minify (src : Source) : Source :=
  let seen := Page.results budget src
  match seen.all Option.isSome with
  | true => firstOf (fun out => Page.agree seen (Page.results budget out)) src (shorter src (seen.headD none))
  | false => src

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on that page: in the engine of each browser and for every list of choices
the output shows what the input shows, in the same order, and ends in the same way, and no run of either ends because the model gives up. -/
theorem minify_correct (src : Source) : minify src = src ∨ Page.Same src (minify src) := by
  unfold minify
  simp only
  split
  · exact (firstOf_spec (is := fun out => Page.agree (Page.results budget src) (Page.results budget out)) (src := src)
      (shorter src ((Page.results budget src).headD none))).imp id Page.check_sound
  · exact .inl rfl

end Minify
