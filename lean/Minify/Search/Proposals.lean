import Minify.Search.Compute
import Minify.Search.Finish
import Facts.Syntax.Parse
import Facts.Syntax.PrintTokens
import Facts.Syntax.Read

/-!
# What the search proposes

Shorter scripts for a given one (spec 040 FR2): its simple forms, from the boldest to the safest, and the script with other names. Nothing here is trusted: the check
decides about each.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

/-- The view of a source that is a script. -/
def viewOfSource (src : Source) : Option (Ecma.ParseNode × Script) :=
  match parseScript src with
  | .ok tree => match viewOf src tree with
    | .ok view => some (tree, view)
    | .error _ => none
  | .error _ => none

/-- What can be taken for granted, from the most to nothing. -/
def liberties : List Liberties := [
  {}, { jobs := false }, { types := false }, { rounds := false }, { types := false, rounds := false }, { types := false, parameters := false },
  { results := false, parameters := false, types := false, rounds := false, jobs := false },
  { results := false, arrows := false, parameters := false, types := false, rounds := false, jobs := false }]

/-- The simple forms of a script. A text that is put together in one of them can be a template or a sum. -/
def simpleForms (view : Script) : List Source :=
  liberties.flatMap fun lib =>
    let ss := simplify lib view
    [Properties.Choice.all, .own, .none].flatMap fun properties => [textFor lib ss { properties }, textFor lib ss { properties } false]

/-- What the search proposes for a script that the quick evaluator doesn't know. -/
def proposals (src : Source) : List Source :=
  match viewOfSource src with
    | some (tree, view) =>
      simpleForms view ++ [Properties.Choice.all, .own, .none].map (fun properties => print (named view { properties })) ++ [print view, printTokens src tree]
    | none => []

end Minify.Search
