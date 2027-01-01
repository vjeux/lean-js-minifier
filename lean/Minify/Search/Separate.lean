import Minify.Search.Climb
import Minify.Search.Proposals

/-!
# Parts that have nothing to do with each other

A file is often made of several programs, each in a function of its own. The search works on each of them alone (spec 040 FR4): a run of a part is shorter than one of the
whole, and what is best for one part doesn't depend on the others. Names can be used again in each part.

Where a script can be cut is found by its names first, and then the quick evaluator has to agree: the parts have to show, one after the other, what the whole shows.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

/-- The statements of a script in groups that have no variable of it in common, one after the other. Small ones stay together. -/
def separate (ss : Script) (least : Nat := 400) : List Script := Id.run do
  if ss.any (· matches .directive _) then return [ss]
  let ss := (resolve ss).1
  let top : NameSet := .ofList (varNames ss ++ lexicalNames ss)
  let names := (ss.map fun s => varNames [s] ++ lexicalNames [s] ++ (namesIn [s]).toList.filter top.contains).toArray
  let last : Std.HashMap String Nat := names.zipIdx.foldl (fun m (xs, i) => xs.foldl (fun m x => m.insert x i) m) {}
  let mut out : List Script := []
  let mut group : Script := []
  let mut reach := 0
  let mut size := 0
  for (s, i) in ss.zipIdx do
    group := group ++ [s]
    size := size + (print [s]).length
    for x in names[i]! do reach := max reach (last.getD x 0)
    if i ≥ reach && size ≥ least then
      out := out ++ [group]
      group := []
      size := 0
  if group.isEmpty then return out
  return match out.reverse with
    | [] => [group]
    | g :: before => if size ≥ least then out ++ [group] else before.reverse ++ [g ++ group]

/-- A part with what it shows alone, and how long it is when it only prints its answers. -/
structure Piece where
  script : Script
  want : Quick.Report
  printed : Option Nat

/-- The parts, each with what it shows, if they show together what the whole does. Parts that need one before them are joined with that. -/
partial def pieces (want : Quick.Report) (parts : List Script) : List Piece :=
  let runs := (parts.map fun ss => Task.spawn fun _ => Quick.run .print 20000000 ss).map Task.get
  let n := parts.length
  let rec misfit (i at_ : Nat) : List Quick.Report → Option Nat
    | [] => if at_ == want.shown.size then none else some (n - 1)
    | r :: rs =>
      let isLast := i + 1 == n
      if (if isLast then r.ending == want.ending else r.ending == .normal) && want.shown.extract at_ (at_ + r.shown.size) == r.shown then misfit (i + 1) (at_ + r.shown.size) rs else some i
  match misfit 0 0 runs with
  | none => ((parts.zip runs).map fun (script, want) => Task.spawn fun _ =>
      { script, want, printed := if want.ending == .normal then ((printers want.shown.toList).map (·.length)).min? else none : Piece }).map Task.get
  | some i =>
    if n ≤ 1 then [] else
    let i := max i 1
    pieces want (parts.take (i - 1) ++ [(parts.drop (i - 1)).take 2 |>.flatten] ++ parts.drop (i + 1))


/-- What the search finds for a part: its tree with the names that it gets alone, and how long it is when it is printed. `early` has the variables that the part asks for
before they have a value. -/
structure Solved where
  tree : Script
  size : Nat
  early : List String := []

/-- What the search finds for a part. It doesn't look for long where the answers are much shorter. `work` is how many steps all
runs together may take. -/
def solved (effort : Effort) (work fuel : Nat) (limit : Work) (answers : Bool) (p : Piece) : Option Solved :=
  liberties.findSome? fun lib => do
    let g : Goal := { page := .print, lib, want := p.want, fuel, effort, work := limit, length := (print p.script).length }
    let naming : Naming := { properties := .only (ownNames g (resolve p.script).1) }
    let (g, first) ← g.start naming p.script
    let lib := g.lib
    let first := if first.size < large then first else swept g naming first
    let most := if answers then p.printed.getD 500000000 * 2 else 1000000000
    let (_, trace) := explore g naming (min (work / (p.want.used + 1000)) g.limit) first [] most
    let best := trace.headD first
    let tree := withNames lib naming best.script
    return { tree, size := best.size, early := (Quick.run .print fuel (finished tree (how := .assignments []))).early.toList }

/-- The whole from its parts. Where a part is shorter as its answers, those that follow on each other are printed together. -/
def assembled (answers : Bool) (ps : List (Piece × Solved)) : Script :=
  let printed (lines : Array String) : Option Script := do
    let out ← ((printers lines.toList).mergeSort fun a b => a.length ≤ b.length).head?
    return (← viewOfSource out).2
  let isShorter (p : Piece) (size : Nat) : Bool := answers && p.printed.any (· ≤ size)
  let rec go (lines : Array String) (used : NameSet) (n : Nat) : List (Piece × Solved) → Script
    | [] => if lines.isEmpty then [] else (printed lines).getD []
    | (p, s) :: rest =>
      if isShorter p s.size then go (lines ++ p.want.shown) used (n + 1) rest else
      -- A variable that has no value yet can't be one that a part before this had, too.
      let to : Names := .ofList ((s.early.filter used.contains).map fun x => (x, s!"{x}%{n}"))
      let ss := if to.isEmpty then s.tree else s.tree.map (renameStmt to {} {})
      (if lines.isEmpty then [] else (printed lines).getD []) ++ ss ++ go #[] (used.insertMany (varNames ss ++ lexicalNames ss)) (n + 1) rest
  go #[] {} 1 ps

/-- How a script that was made of its parts gets its names: the properties have short ones already. -/
def afterParts : Naming := { properties := .only [] }

/-- A script by its parts, if it has more than one: all of them solved and put together. -/
partial def byParts (g : Goal) (view : Script) (answers : Bool) : Option Candidate := do
  let parts := separate view
  guard (parts.length > 1 && g.page matches .print)
  let ps := pieces g.want parts
  guard (ps.length > 1)
  g.try_ afterParts 1000000000 (assembled answers (all ps))
where
  /-- Some parts at once. -/
  all (ps : List Piece) : List (Piece × Solved) :=
    -- Less for each where there are many parts.
    let effort := { g.effort with ways := max 16 (min g.effort.ways (4 * g.effort.ways / ps.length)) }
    let work := 2000000000 / ps.length
    -- The whole may take twice the steps of the given one, and where these are many, an eighth more: the machine needs half a minute for 100000 of them.
    let fuelOf (p : Piece) : Nat := p.want.used + p.want.used / (if g.want.used > 50000 then 8 else 1) + 1000 / ps.length
    let rec go : List Piece → List (Piece × Solved)
      | [] => []
      | p :: ps =>
        let found := ((p :: ps.take 7).map fun p => Task.spawn fun _ => match solved effort work (fuelOf p) g.work answers p with
          | some s => (p, s)
          | none => (p, { tree := p.script, size := (print p.script).length })).map Task.get
        found ++ go (ps.drop 7)
    go ps

end Minify.Search
