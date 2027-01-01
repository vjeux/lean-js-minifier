import Minify.Search.Finish
import Minify.Search.Quick.Code
import Minify.Search.Variants

/-!
# The search

It starts from the simple form of a script and goes on to the best of its variants, as long as there is a shorter one that shows the same by the quick evaluator (spec 040 FR4). The
number of steps depends on the script alone, and not on the time or on the number of cores.
-/

namespace Minify.Search

open Minify.Syntax

/-- What a search is about: the page, and what the given script shows there. -/
structure Goal where
  page : Quick.Page
  lib : Liberties := {}
  want : Quick.Report
  /-- How much a proposal may do. -/
  fuel : Nat

/-- How many variants are looked at: fewer of a script that does more. -/
def Goal.limit (g : Goal) : Nat := 200000000 / (g.want.used + 1000)

structure Candidate where
  /-- The script with names of their own for all variables. -/
  script : Script
  size : Nat
  text : Source
deriving Inhabited

/-- The tree that is printed for a script. -/
def finalTree (lib : Liberties) (naming : Naming) (ss : Script) : Script := finished (named (if lib.parameters then blanked ss else ss) naming)

def Goal.accepts (g : Goal) (ss : Script) : Bool := (Quick.run g.page g.fuel ss (some g.want.shown)).same g.want

/-- A script as a candidate, if it is shorter than `most` and shows the same. -/
def Goal.try_ (g : Goal) (naming : Naming) (most : Nat) (ss : Script) : Option Candidate :=
  let ss := simplify g.lib ss
  let tree := finalTree g.lib naming ss
  let text := print tree
  if text.length < most && g.accepts tree then some { script := ss, size := text.length, text } else none

/-- Names of properties that somebody sees: those of the standard and of the page, and those that are shown. -/
def keptNames (g : Goal) (ss : Script) : List String :=
  let standard := standardNames
  let (known, own) := (Properties.ofScript ss).order.toList.partition standard.contains
  let works (kept : List String) : Bool := g.accepts (named ss { properties := .but kept })
  -- One after the other gets a short name, if that works.
  let rec go : List String → List String → List String
    | [], kept => kept
    | x :: rest, kept => if works (rest ++ kept) then go rest kept else go rest (x :: kept)
  go known (if works known then [] else go own known)

/-- The best candidate for each of some scripts, looked for side by side. -/
def bestOf (g : Goal) (naming : Naming) (most : Nat) (banned : List Source) (scripts : List Script) : Option Candidate :=
  let tasks := scripts.map fun ss => Task.spawn fun _ => if g.accepts ss then g.try_ naming most ss else none
  ((tasks.filterMap Task.get).filter fun c => !banned.contains c.text).foldl (fun (best : Option Candidate) c => if best.any (·.size ≤ c.size) then best else some c) none

/-- How many variants are looked at together. -/
def chunk : Nat := 64

/-- Goes to shorter variants until there is none, or until `limit` of them were looked at. Gives their number, and the way, the shortest first. -/
partial def climb (g : Goal) (naming : Naming) (limit : Nat) (best : Candidate) (banned : List Source := []) : Nat × List Candidate :=
  pass best [] 0 0 false (variantsOf best.script)
where
  variantsOf (ss : Script) : Array Script :=
    let (ss, scopes) := resolve ss
    let c := Ctx.of ss g.lib
    (wideVariants c scopes ss ++ narrowVariants ss).toArray
  pass (best : Candidate) (trace : List Candidate) (seen i : Nat) (found : Bool) (vs : Array Script) : Nat × List Candidate :=
    if seen > limit then (seen, best :: trace)
    else if i ≥ vs.size then
      if found then pass best trace seen 0 false vs else (seen, best :: trace)
    else
      let part := (vs.extract i (i + chunk)).toList
      match bestOf g naming best.size banned part with
      | some c => pass c (best :: trace) (seen + part.length) i true (variantsOf c.script)
      | none => pass best trace (seen + part.length) (i + chunk) found vs

end Minify.Search
