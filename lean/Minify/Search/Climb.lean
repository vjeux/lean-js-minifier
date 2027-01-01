import Minify.Search.Finish
import Minify.Search.Quick.Code
import Minify.Search.Variants

/-!
# The search

It starts from the simple form of a script and goes on to the best of its variants, as long as there is a shorter one that shows the same by the quick evaluator (spec 040
FR4). The number of steps depends on the script alone, and not on the time or on the number of cores.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

/-- What a search is about: the page, and what the given script shows there. -/
structure Goal where
  page : Quick.Page
  lib : Liberties := {}
  want : Quick.Report
  /-- How much a proposal may do. -/
  fuel : Nat

/-- How many variants are looked at: fewer of a script that does more. -/
def Goal.limit (g : Goal) : Nat := 2000000000 / (g.want.used + 1000)

structure Candidate where
  /-- The script with names of their own for all variables. -/
  script : Script
  size : Nat
  text : Source
  /-- The last change on the way to it. -/
  how : Option Change := none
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

/-- Names of properties that nobody sees: not those of the standard and of the page where they are needed, and not those that are shown. -/
def ownNames (g : Goal) (ss : Script) : List String :=
  let standard := standardNames
  let (known, own) := (Properties.ofScript ss).order.toList.partition standard.contains
  let works (names : List String) : Bool := g.accepts (named ss { properties := .only names })
  -- One after the other gets a short name, if that works.
  let add (names : List String) (x : String) : List String := if works (x :: names) then x :: names else names
  known.foldl add (if works own then own else own.foldl add [])

/-- The best candidate for each of some scripts, looked for side by side. -/
def bestOf (g : Goal) (naming : Naming) (most : Nat) (vs : List Variant) : Option Candidate :=
  let tasks := vs.map fun (how, made) => Task.spawn fun _ =>
    let ss := made ()
    if g.accepts ss then (g.try_ naming most ss).map fun c => { c with how := some how } else none
  (tasks.filterMap Task.get).foldl (fun (best : Option Candidate) c => if best.any (·.size ≤ c.size) then best else some c) none

/-- How many clicks a page is looked at, and after how many what it shows comes again: if it does, long enough to see that twice. -/
def visitFor (view : Script) : Quick.Page :=
  let shown := (Quick.run (.button 64) 20000000 view).shown.toList
  let rounds := (shown.splitBy fun _ b => b != "\x00click").toArray
  let n := rounds.size
  let isPeriod (from_ p : Nat) : Bool := (List.range (n - p - from_)).all fun i => rounds[from_ + i]! == rounds[from_ + i + p]!
  let found := (List.range 21).findSome? fun p => if p == 0 then none else (List.range 8).findSome? fun t => if t + 2 * p < n && isPeriod (t + 1) p then some (t, p) else none
  match found with
  | some (t, p) => .button (max 8 (t + 2 * p + 2)) p
  | none => .button 12

/-- The literal of a value. -/
def literalOf : Quick.Value → Option Expr
  | .undef => some .undefined
  | .null => some .null
  | .bool b => some (.bool b)
  | .num x => if x.isFinite then some (negative x) else none
  | .str s => some (.text s)
  | _ => none

/-- A script with a literal for a part that has the same value each time. -/
def known (g : Goal) (c : Ctx) (ss : Script) : List Variant :=
  let (looking, parts) := probed ss
  let r := Quick.run g.page (g.fuel * 4) looking
  parts.toList.zipIdx.filterMap fun (part, n) => do
    let .always v ← r.probes[n]? | none
    let e ← literalOf v
    guard (measured c e ≤ measured c part)
    return (.part part e, fun _ => (numbered (fun m f => if m == n then e else f) ss).1)

/-- How many variants are looked at together. -/
def chunk : Nat := 64

/-- The variants of a script, those first that are right most often. -/
def variantsOf (g : Goal) (ss : Script) (banned : List Change) : Array Variant :=
  let (ss, scopes) := resolve ss
  let c := Ctx.of ss g.lib
  let all := (known g c ss).toArray ++ wideVariants c scopes ss ++ narrowVariants ss ++ lateVariants scopes ss
  if banned.isEmpty then all else all.filter fun (how, _) => !banned.contains how

/-- The same in an order that a number gives. With 0 they stay as they are. -/
def shuffled (seed : Nat) (vs : Array Variant) : Array Variant := Id.run do
  if seed == 0 then return vs
  let mut s : UInt64 := seed.toUInt64 * 0x9E3779B97F4A7C15 + 1
  let mut vs := vs
  for k in [1:vs.size] do
    let i := vs.size - k
    s := s ^^^ (s <<< 13)
    s := s ^^^ (s >>> 7)
    s := s ^^^ (s <<< 17)
    vs := vs.swapIfInBounds i (s.toNat % (i + 1))
  return vs

/-- Goes to shorter variants until there is none, or until `limit` of them were looked at. Gives their number, and the way, the shortest first. Each `seed` is another
way. -/
partial def climb (g : Goal) (naming : Naming) (limit : Nat) (best : Candidate) (banned : List Change := []) (seed : Nat := 0) : Nat × List Candidate :=
  pass best [] 0 0 false (shuffled seed (variantsOf g best.script banned))
where
  pass (best : Candidate) (trace : List Candidate) (seen i : Nat) (found : Bool) (vs : Array Variant) : Nat × List Candidate :=
    if seen > limit then (seen, best :: trace)
    else if i ≥ vs.size then
      if found then pass best trace seen 0 false vs else (seen, best :: trace)
    else
      let part := (vs.extract i (i + chunk)).toList
      match bestOf g naming best.size part with
      | some c => pass c (best :: trace) (seen + part.length) i true (shuffled seed (variantsOf g c.script banned))
      | none => pass best trace (seen + part.length) (i + chunk) found vs

/-- The variants of a script that show the same and aren't longer than `most`, the shortest first, each text once. -/
def neighbors (g : Goal) (naming : Naming) (most : Nat) (banned : List Change) (from_ : Candidate) : Nat × List Candidate :=
  let vs := variantsOf g from_.script banned
  let tasks := (List.range (vs.size / 16 + 1)).map fun k => Task.spawn fun _ =>
    (vs.extract (k * 16) (k * 16 + 16)).toList.filterMap fun (how, made) =>
      let ss := made ()
      if g.accepts ss then (g.try_ naming (most + 1) ss).map fun c => { c with how := some how } else none
  let all := (tasks.flatMap Task.get).filter fun c => c.text != from_.text
  let all := all.mergeSort fun a b => a.size ≤ b.size
  let (_, out) := all.foldl (fun (seen, out) c => let k := Source.toText c.text; if seen.contains k then (seen, out) else (seen.insert k, c :: out)) (({} : NameSet), [])
  (vs.size, out.reverse)

/-- How much longer a script can be from which the search goes on, and how many of these it takes. -/
def slack : Nat := 8
def width : Nat := 32

/-- How many ways down are tried at first. -/
def ways : Nat := 8

/-- Climbs in some ways, and when the best of them comes to an end, climbs again from scripts nearby that are a bit longer. When the first way ends with more than `most`, that is all. -/
partial def explore (g : Goal) (naming : Naming) (limit : Nat) (first : Candidate) (banned : List Change := []) (most : Nat := 1000000000) : Nat × List Candidate :=
  let (seen, trace) := climb g naming limit first banned
  if (trace.headD first).size > most then (seen, trace) else
  -- The other ways only when they can come to their ends.
  let each := (limit - seen) / (2 * ways)
  let others := if each < seen then [] else
    ((List.range (ways - 1)).map fun i => Task.spawn fun _ => climb g naming each first banned (i + 1)).map Task.get
  let best := others.foldl (fun (a : List Candidate) r => if (r.2.headD first).size < (a.headD first).size then r.2 else a) trace
  go (seen + (others.map (·.1)).sum) best
where
  go (seen : Nat) (trace : List Candidate) : Nat × List Candidate :=
    match trace with
    | [] => (seen, trace)
    | best :: _ =>
      if seen > limit then (seen, trace) else
      let (n, near) := neighbors g naming (best.size + slack) banned best
      let tasks := (near.take width).map fun c => Task.spawn fun _ => climb g naming (limit / width) c banned
      let found := tasks.map Task.get
      let seen := found.foldl (fun n r => n + r.1) (seen + n)
      let better := found.foldl (fun (b : Option (List Candidate)) r =>
        let size (t : List Candidate) : Nat := (t.headD best).size
        if size r.2 < (b.map size).getD best.size then some r.2 else b) none
      match better with
      | some t => go seen (t ++ trace)
      | none => (seen, trace)

end Minify.Search
