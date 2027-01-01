import Minify.Search.Compute
import Minify.Search.Finish
import Minify.Syntax.Parse
import Minify.Syntax.PrintTokens
import Minify.Syntax.Read

/-!
# What the search proposes

Shorter scripts for a given one (spec 040 FR2): its simple forms, from the boldest to the safest, the script with other names, and the script that only shows what is already known.
Nothing here is trusted: the check decides about each.
-/

namespace Minify.Search

open Minify.Syntax

/-- The view of a source that is a script. -/
def viewOfSource (src : Source) : Option (Ecma.ParseNode × Script) :=
  match parseScript src with
  | .ok tree => match viewOf src tree with
    | .ok view => some (tree, view)
    | .error _ => none
  | .error _ => none

/-- What can be taken for granted, from the most to nothing. -/
def liberties : List Liberties := [{}, { types := false }, { types := false, parameters := false }, ⟨false, true, false, false⟩, ⟨false, false, false, false⟩]

/-- The simple forms of a script. A text that is put together in one of them can be a template or a sum. -/
def simpleForms (view : Script) : List Source :=
  liberties.flatMap fun lib =>
    let ss := simplify lib view
    [Properties.Choice.all, .own, .none].flatMap fun properties => [textFor lib ss { properties }, textFor lib ss { properties } false]

/-- What the search proposes for a script that shows `shown`. -/
def proposals (src : Source) (shown : Option Shown) : List Source :=
  (computed shown).toList ++ match viewOfSource src with
    | some (tree, view) =>
      simpleForms view ++ [Properties.Choice.all, .own, .none].map (fun properties => print (named view { properties })) ++ [print view, printTokens src tree]
    | none => []

end Minify.Search
