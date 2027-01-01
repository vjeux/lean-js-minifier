import Minify.Search.Finish
import Minify.Search.Quick.Code
import Minify.Search.Variants
import Minify.Search.Work

/-!
# The search

It starts from the simple form of a script and goes on to the best of its variants, as long as there is a shorter one that shows the same by the quick evaluator (spec 040
FR4). The number of steps depends on the script alone, and not on the time or on the number of cores.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

/-- How much the search does. All of it is counted, so what it finds doesn't depend on the time or on the number of cores. -/
structure Effort where
  /-- How many ways down are tried at most, and how many at once. Where the first step leads is a matter of luck, and the best end is often one that few ways come to. -/
  ways : Nat := 128
  together : Nat := 16
  /-- When so many ways have come to the best end, there is hardly a better one. -/
  enough : Nat := 8
  /-- From how many ends the search goes on. -/
  ends : Nat := 3
  /-- How much longer a script can be from which the search goes on, and how many of these it takes. -/
  slack : Nat := 8
  width : Nat := 32

/-- What a search is about: the page, and what the given script shows there. -/
structure Goal where
  page : Quick.Page
  lib : Liberties := {}
  want : Quick.Report
  /-- How many calls and rounds of loops a run may have. -/
  fuel : Nat
  effort : Effort := {}
  /-- How many steps all runs together may take, where that isn't what a page usually gets. -/
  steps : Option Nat := none
  /-- A script that isn't shorter than this is of no use. -/
  useful : Nat := 1000000000
  /-- How much work the output may do, and how long the given script is. Reading it takes work, too. -/
  work : Work := {}
  length : Nat := 0

/-- How many variants are looked at: fewer of a script that does more. On a page that never ends there are no answers to print, so the program has to be short, and gets
more. -/
def Goal.limit (g : Goal) : Nat := (g.steps.getD (match g.page with | .print => 500000000 | .button .. => 2000000000)) / (g.want.used + 1000)

structure Candidate where
  /-- The script with names of their own for all variables. -/
  script : Script
  size : Nat
  text : Source
  /-- The last change on the way to it. -/
  how : Option Change := none
  /-- About how much of the given script's work it does, in thousandths. -/
  work : Nat := 1000
deriving Inhabited

/-- A simple script with its final names. -/
def withNames (lib : Liberties) (naming : Naming) (ss : Script) : Script := named (if lib.parameters then blanked ss else ss) naming


/-- Whether a run shows what the given script shows, and has no variables without a declaration but those of that script and these. -/
def Goal.fits (g : Goal) (r : Quick.Report) (own : List String := []) : Bool := r.same g.want && r.loose.all fun x => g.want.loose.contains x || own.contains x

/-- About how much of the given script's work a script of some length does, in thousandths, in the event where that is most. Some steps more don't count. -/
def Goal.workOf (g : Goal) (r : Quick.Report) (length : Nat) : Nat :=
  let reading (n : Nat) : Nat := 11000 + 72 * n
  (g.want.work.zip r.work).zipIdx.foldl (init := 0) fun m ((a, b), i) =>
    let (a, b) := if i == 0 then (a + reading g.length, b + reading length) else (a, b - 30)
    max m (b * 1000 / (a + 1))

/-- The most that a script may do, in thousandths of the given one's work. -/
def Goal.mostWork (g : Goal) : Nat := match g.work.eighths with
  | none => 1000000000
  | some n => n * 125

/-- Work that is too much counts as length: four thousandths are a letter. So the search finds its way back to less. -/
def Goal.sizeWith (g : Goal) (length work : Nat) : Nat := length + (work - g.mostWork) / 4

def Goal.accepts (g : Goal) (ss : Script) : Bool := g.fits (Quick.run g.page g.fuel ss (some g.want.shown))

/-- A script as a candidate, if it is shorter than `most` and shows the same. Its variables are made in the way that is best. -/
def Goal.try_ (g : Goal) (naming : Naming) (most : Nat) (ss : Script) : Option Candidate := do
  let ss := simplify g.lib ss
  let whole := withNames g.lib naming ss
  let try_ (how : MadeBy) : Option Candidate := do
    let tree := finished whole (how := how)
    let text := print tree
    guard (text.length < most)
    let r := Quick.run g.page g.fuel tree (some g.want.shown)
    guard (g.fits r (if how matches .assignments _ then varNames whole else []))
    let work := g.workOf r text.length
    let size := g.sizeWith text.length work
    guard (size < most)
    return { script := ss, size, text, work }
  let loose : Option Candidate := if !g.lib.loose then none else
    (try_ (.assignments [])).or do
      let r := Quick.run g.page g.fuel (finished whole (how := .assignments [])) (some g.want.shown)
      guard !r.early.isEmpty
      try_ (.assignments r.early.toList)
  let orVar (c : Candidate) : Candidate := match try_ .var with
    | some d => if d.size < c.size && d.work ≤ max 1000 c.work then d else c
    | none => c
  let declared : Option Candidate := match try_ (.let_ .outside) with
    -- Only in the head of a loop `var` can be shorter.
    | some c => some (if whole.any (· matches .for_ .. | .forIn .. | .forOf ..) then orVar c else c)
    | none => match try_ (.let_ .first) with
      | some c => some (orVar c)
      | none => try_ .var
  match loose, declared with
  | some a, some b => return if a.size ≤ b.size then a else b
  | a, b => a.or b

/-- Where the search starts: the simple form of a script. When that does too much, its functions keep their loops. -/
def Goal.start (g : Goal) (naming : Naming) (view : Script) : Option (Goal × Candidate) := do
  let first ← g.try_ naming 1000000000 view
  if first.work ≤ g.mostWork then return (g, first)
  let g' : Goal := { g with lib := { g.lib with loops := false } }
  match g'.try_ naming 1000000000 view with
  | some other => if other.size < first.size then return (g', other) else return (g, first)
  | none => return (g, first)

/-- Names of properties that nobody sees: not those of the standard and of the page where they are needed, and not those that are shown. -/
def ownNames (g : Goal) (ss : Script) : List String :=
  let standard := standardNames
  let (known, own) := (Properties.ofScript ss).order.toList.partition standard.contains
  let works (names : List String) : Bool := g.accepts (named ss { properties := .only names })
  -- One after the other gets a short name, if that works.
  let add (names : List String) (x : String) : List String := if works (x :: names) then x :: names else names
  known.foldl add (if works own then own else own.foldl add [])

/-- The best of some variants of a candidate that are shorter than it, looked for side by side. -/
def bestOf (g : Goal) (naming : Naming) (from_ : Candidate) (vs : List Variant) : Option Candidate :=
  let tasks := vs.map fun (how, made) => Task.spawn fun _ =>
    let ss := made ()
    if g.accepts ss then (g.try_ naming from_.size ss).map fun c => { c with how := some how } else none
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

/-- A script with a literal for a part: first for those that have the same value each time, and then for those that have a few, as maybe only one of these matters. -/
def known (g : Goal) (c : Ctx) (ss : Script) : List Variant :=
  let (looking, parts) := probed ss
  let r := Quick.run g.page (g.fuel * 4) looking
  let all := parts.toList.zipIdx.flatMap fun (part, n) => match r.probes[n]? with
    | some (.few vs) => vs.toList.filterMap fun v => do
      let e ← literalOf v
      guard (measured c e ≤ measured c part)
      return (vs.size == 1, ((.part part e, fun _ => (numbered (fun m f => if m == n then e else f) ss).1) : Variant))
    | _ => []
  let (sure, others) := all.partition (·.1)
  (sure ++ others).map (·.2)


/-- How long a script is that is called large. For such a one the search begins with larger steps. -/
def large : Nat := 2500

/-- A script without what never runs, and with a value in the place of what always has that value, all at once. Where that isn't right, one half after the other. -/
partial def swept (g : Goal) (naming : Naming) (c : Candidate) (rounds : Nat := 4) : Candidate :=
  let ss := (resolve c.script).1
  let ctx := Ctx.of ss g.lib
  let (looking, parts) := probed ss
  let r := Quick.run g.page (g.fuel * 4) looking
  if r.ending != g.want.ending then c else
  let edit (n : Nat) (part : Expr) : Option Expr := match (r.probes[n]?).getD .never with
    | .never => if part matches .name _ then none else some zero
    | .few #[v] => if (effectOf part).isPure then (literalOf v).filter fun e => measured ctx e ≤ measured ctx part else none
    | _ => none
  let edits := parts.zipIdx.filterMap fun (part, n) => (edit n part).map fun e => (n, e)
  let put (edits : Array (Nat × Expr)) : Script :=
    let to : Std.HashMap Nat Expr := .ofList edits.toList
    (numbered (fun n e => to.getD n e) ss).1
  let rec fitting (sure new : Array (Nat × Expr)) (left : Nat) : Array (Nat × Expr) × Nat :=
    if new.isEmpty || left == 0 then (sure, left)
    else if g.accepts (put (sure ++ new)) then (sure ++ new, left - 1)
    else if new.size == 1 then (sure, left - 1)
    else
      let (sure, left) := fitting sure (new.extract 0 (new.size / 2)) (left - 1)
      fitting sure (new.extract (new.size / 2) new.size) left
  match g.try_ naming c.size (put (fitting #[] edits 200).1) with
  | some new => if rounds == 0 then new else swept g naming new (rounds - 1)
  | none => c

/-- The variants of a script in groups, those first that are right most often. -/
def variantGroups (g : Goal) (banned : List Change) : Array (Script → Array Variant) :=
  let group (f : Ctx → Scopes → Script → Array Variant) (ss : Script) : Array Variant :=
    let (ss, scopes) := resolve ss
    let all := f (Ctx.of ss g.lib) scopes ss
    if banned.isEmpty then all else all.filter fun (how, _) => !banned.contains how
  #[group fun c _ ss => (known g c ss).toArray, group wideVariants, group fun _ _ ss => narrowVariants ss, group fun _ scopes ss => lateVariants scopes ss]

/-- All variants of a script. -/
def variantsOf (g : Goal) (ss : Script) (banned : List Change) : Array Variant := (variantGroups g banned).flatMap fun group => group ss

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
way. The best of `chunk` variants is taken each time. While there is none, more and more of them are looked at together, so that they don't wait for each other. -/
partial def climb (g : Goal) (naming : Naming) (limit : Nat) (best : Candidate) (banned : List Change := []) (seed : Nat := 0) (chunk : Nat := 64) : Nat × List Candidate :=
  pass best [] 0 0 0 chunk false (groups[0]! best.script)
where
  -- The usual way makes a group of variants when it comes there, as that takes long for a large script.
  groups : Array (Script → Array Variant) := if seed == 0 then variantGroups g banned else #[fun ss => shuffled seed (variantsOf g ss banned)]
  pass (best : Candidate) (trace : List Candidate) (seen k i size : Nat) (found : Bool) (vs : Array Variant) : Nat × List Candidate :=
    if seen > limit then (seen, best :: trace)
    else if i ≥ vs.size then
      if k + 1 < groups.size then pass best trace seen (k + 1) 0 size found (groups[k + 1]! best.script)
      else if found then pass best trace seen 0 0 size false (groups[0]! best.script) else (seen, best :: trace)
    else
      let part := (vs.extract i (i + size)).toList
      match bestOf g naming best part with
      | some c => pass c (best :: trace) (seen + part.length) k i chunk true (groups[k]! c.script)
      | none => pass best trace (seen + part.length) k (i + size) (min 512 (size * 2)) found vs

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


/-- Climbs in many ways, and from the best ends climbs again from scripts nearby that are a bit longer, until there is nothing better. When the first way ends with more
than `most`, that is all. -/
partial def explore (g : Goal) (naming : Naming) (limit : Nat) (first : Candidate) (banned : List Change := []) (most : Nat := 1000000000) : Nat × List Candidate :=
  let (seen, trace) := climb g naming limit first banned
  if sizeOf trace > most then (seen, trace) else
  -- Where not all ways can come to their ends, those go on that are ahead.
  let (seen, traces) := if (limit / 2 - seen) / seen < g.effort.ways then race seen trace else more 1 seen [trace]
  let sorted := traces.mergeSort fun a b => sizeOf a ≤ sizeOf b
  let (_, starts) := sorted.foldl (fun (texts, out) t => let text := (t.headD first).text; if texts.contains text then (texts, out) else (text :: texts, t :: out)) (([] : List Source), [])
  let starts := starts.reverse.take (max 1 g.effort.ends)
  -- What one way takes.
  let each := seen / traces.length + 1
  starts.zipIdx.foldl (fun (seen, best) (t, i) =>
    let (n, t) := go each (seen + (limit - seen) / (starts.length - i)) seen t
    (n, if sizeOf t < sizeOf best then t else best)) (seen, starts.headD trace)
where
  sizeOf (t : List Candidate) : Nat := (t.headD first).size
  /-- A way takes fewer variants when it looks at a few at once, and some 64 at once keep all cores busy. -/
  chunkFor (ways : Nat) : Nat := max 16 (64 / (ways + 1))
  /-- Many ways for a quarter of the length of the first one, the best third of them for another quarter, and the best eighth to their ends. Who is ahead early is most
  often among the best in the end. All together take half of the variants. -/
  race (each : Nat) (trace : List Candidate) : Nat × List (List Candidate) :=
    let n := min g.effort.ways ((limit / 2 - each) * 5 / (2 * each))
    if n < 3 then (each, [trace]) else
    let run (from_ : List (List Candidate × Nat)) (limit : Nat) : Nat × List (List Candidate × Nat) :=
      let found := (groups from_).flatMap fun some => (some.map fun (t, seed) => Task.spawn fun _ =>
        let (k, t') := climb g naming limit (t.headD first) banned seed (chunkFor some.length)
        (k, t' ++ t.drop 1, seed)).map Task.get
      ((found.map (·.1)).sum, (found.map (·.2)).mergeSort fun a b => sizeOf a.1 ≤ sizeOf b.1)
    let (a, all) := run ((List.range n).map fun i => ([first], i + 1)) (each / 4)
    let (b, all) := run (all.take (max 2 (n / 3))) (each / 4)
    let (c, all) := run (all.take (max 1 (n / 8))) (2 * each)
    (each + a + b + c, trace :: all.map (·.1))
  /-- As many at once as fit. -/
  groups (ts : List (List Candidate × Nat)) : List (List (List Candidate × Nat)) :=
    if ts.isEmpty then [] else ts.take 32 :: groups (ts.drop 32)
  /-- More ways, until the best end was found often enough. They use up half of the variants at most. -/
  more (n seen : Nat) (traces : List (List Candidate)) : Nat × List (List Candidate) :=
    let best := traces.foldl (fun m t => min m (sizeOf t)) (sizeOf (traces.headD []))
    let next := min g.effort.together ((limit / 2 - seen) / (seen / n + 1))
    if n > g.effort.ways || next == 0 || traces.countP (sizeOf · == best) ≥ g.effort.enough then (seen, traces) else
    let found := ((List.range next).map fun i => Task.spawn fun _ => climb g naming (limit / g.effort.together) first banned (n + i) (chunkFor next)).map Task.get
    more (n + next) (seen + (found.map (·.1)).sum) (traces ++ found.map (·.2))
  /-- Goes on from the scripts near the best one. A way from there takes half of a whole one. -/
  go (each limit seen : Nat) (trace : List Candidate) : Nat × List Candidate :=
    match trace with
    | [] => (seen, trace)
    | best :: _ =>
      let width := min g.effort.width ((limit - seen) * 2 / each - 1)
      if width == 0 then (seen, trace) else
      let (n, near) := neighbors g naming (best.size + g.effort.slack) banned best
      let tasks := (near.take width).map fun c => Task.spawn fun _ => climb g naming (limit / g.effort.width) c banned 0 (chunkFor width)
      let found := tasks.map Task.get
      let seen := found.foldl (fun n r => n + r.1) (seen + n)
      let better := found.foldl (fun (b : Option (List Candidate)) r =>
        let size (t : List Candidate) : Nat := (t.headD best).size
        if size r.2 < (b.map size).getD best.size then some r.2 else b) none
      match better with
      | some t => go each limit seen (t ++ trace)
      | none => (seen, trace)

end Minify.Search
