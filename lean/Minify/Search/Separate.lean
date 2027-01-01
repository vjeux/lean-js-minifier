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
      { script, want, printed := if want.ending == .normal && !want.shown.any (·.startsWith Quick.ofAnError) then ((printers want.shown.toList).map (·.length)).min? else none : Piece }).map Task.get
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

/-- A script whose variables aren't declared, but made by assignments. -/
def undeclared (ss : Script) : Script :=
  let sets (ds : List Slot) : List Expr := ds.filterMap fun | .slot p (some e) => some (.assign none p e) | _ => none
  ss.flatMap fun
    | .decl .var ds => headed (sets ds)
    | .for_ (some (.decl .var ds)) t st b => [.for_ (headed (sets ds)).head? t st b]
    | .forIn (.decl .var p none) e b => [.forIn (.assign p) e b]
    | .forOf a (.decl .var p none) e b => [.forOf a (.assign p) e b]
    | s => [s]

/-- A part as the text that was found for it. Its variables are declared with `var`, as another part can have the same ones. -/
def solvedAs (src out : Source) (script : Script) (fuel : Nat) : Solved := match viewOfSource out with
  | some (_, tree) =>
    let tree := tree.map fun | .decl .let_ ds => .decl .var ds | s => s
    { tree, size := out.length, early := (Quick.run .print fuel (undeclared tree)).early.toList }
  | none => { tree := script, size := src.length }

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
partial def byParts (want : Quick.Report) (view : Script) (answers : Bool) (solve : (steps fuel : Nat) → Effort → Piece → Solved) : Option Script := do
  let parts := separate view
  guard (parts.length > 1)
  let ps := pieces want parts
  guard (ps.length > 1)
  return assembled answers (all ps)
where
  /-- Each part alone, 16 at once. The longest come first, so that all are done at about the same time. -/
  all (ps : List Piece) : List (Piece × Solved) :=
    -- Less for each where there are many parts.
    let effort : Effort := { ways := max 16 (min 128 (512 / ps.length)) }
    let steps := min 500000000 (2000000000 / ps.length)
    let fuelOf (p : Piece) : Nat := p.want.used * 2 + 1000 / ps.length
    let order := (ps.zipIdx.mergeSort fun a b => a.1.want.used ≥ b.1.want.used).zipIdx
    let found := ((List.range 16).map fun k => Task.spawn fun _ =>
      (order.filter fun (_, j) => j % 16 == k).map fun ((p, i), _) => (i, p, solve steps (fuelOf p) effort p)).flatMap Task.get
    (found.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

end Minify.Search
