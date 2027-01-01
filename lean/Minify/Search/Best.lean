import Minify.Search.Separate

/-!
# The best script that passes the check

The quick evaluator finds short scripts, and the check of the page decides about them (spec 040 FR4). It is asked as few times as possible: about the shortest script
first, and when it says no, about some on the way to that one. Then the search goes on from the shortest one that passed, without the step that was refused.

What comes out carries the answer of the check, so the theorem of a page needs to know nothing of what is done here.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source Shown)

/-- The given script, or one that the check said yes to. -/
def Checked (is : Source → Bool) (src : Source) : Type := { out : Source // out = src ∨ is out = true }

section
variable {is : Source → Bool} {src : Source}

instance : Inhabited (Checked is src) := ⟨⟨src, .inl rfl⟩⟩

/-- Asks the check. -/
def askedOf (is : Source → Bool) (src out : Source) : Option (Checked is src) := if h : is out = true then some ⟨out, .inr h⟩ else none

/-- What has been found, how many more questions there are, what the check said no to, and how often. -/
structure Progress' (is : Source → Bool) (src : Source) where
  best : Checked is src
  left : Nat
  refused : List Source := []
  noes : Nat := 0

abbrev Ask (is : Source → Bool) (src : Source) := StateM (Progress' is src)

/-- Whether the check says yes to a script. The shortest one is kept. Nothing is asked twice that was refused. -/
def ask (out : Source) : Ask is src Bool := do
  let s ← get
  if s.left == 0 then return false
  if s.refused.contains out then
    set { s with noes := s.noes + 1 }
    return false
  match askedOf is src out with
  | some c =>
    set { s with left := s.left - 1, best := if out.length < s.best.val.length then c else s.best }
    return true
  | none =>
    set { s with left := s.left - 1, refused := out :: s.refused, noes := s.noes + 1 }
    return false

/-- The first place in a row of scripts, each shorter than the one behind it, from which on all pass. The last one has passed. -/
partial def bisect (row : Array Source) (bad good : Nat) : Ask is src Nat := do
  if good ≤ bad + 1 then return good
  let mid := (bad + good) / 2
  if ← ask row[mid]! then bisect row bad mid else bisect row mid good

/-- How many events the quick evaluator looks at for a script. -/
def eventsFor (page : Quick.Page) (src : Source) : Nat := match page, viewOfSource src with
  | .button .., some (_, view) => match visitFor view with | .button n _ => n | .print => 0
  | _, _ => 0

/-- Searches, asks, and goes on from what passed without the step that didn't. -/
partial def improve (g : Goal) (naming : Naming) (from_ : Candidate) (isSure : Bool) (banned : List Change) (rounds : Nat) : Ask is src Unit := do
  -- All the ways together save a half at most of what the first one comes to. So they are in vain when something much shorter is there, such as the answers alone.
  let most := min g.useful (← get).best.val.length
  let (_, trace) := explore g naming g.limit from_ banned (most * 2)
  -- The machine would refuse what does too much.
  let row := (trace.filter fun c => c.work ≤ g.mostWork + g.mostWork / 50).toArray
  let some first := row[0]? | return ()
  if first.text.length ≥ most then return ()
  if ← ask first.text then return ()
  if (← get).left == 0 || row.size ≤ 1 then return ()
  if rounds == 0 then discard (ask from_.text); return ()
  -- The one that it started from comes last.
  unless isSure do
    unless ← ask from_.text do return ()
  let i ← bisect (row.map (·.text)) 0 (row.size - 1)
  let some good := row[i]? | return ()
  let some refused := row[i - 1]? | return ()
  improve g naming good true (refused.how.toList ++ banned) (rounds - 1)

/-- Asks about scripts from the shortest to the longest, until one passes. -/
def firstOf (outs : List Source) : Ask is src Unit := do
  for out in (outs.mergeSort fun a b => a.length ≤ b.length).eraseDups do
    let s ← get
    if out.length ≥ s.best.val.length || s.left == 0 then return
    if ← ask out then return


/-- Looks for short scripts with one set of liberties after the other, as long as the check refuses something. `make` says what the search is about, `joined` is a script
that was made of its parts, and `printer` one that only prints the answers. -/
def withLiberties (make : Liberties → Goal) (view : Script) (joined : Option Script := none) (printer : Option Source := none) : Ask is src Unit := do
  for lib in liberties do
    let g := make lib
    let naming : Naming := { properties := .only (ownNames g (resolve view).1) }
    if let some (g, first) := g.start naming view then
      let before ← get
      let whole : Ask is src Unit := do improve g naming (if first.size < large then first else swept g naming first) false [] 6
      -- A part has a function around its loops where it would do too much without.
      let g' : Goal := { g with lib := { g.lib with loops := false } }
      match joined.bind (g'.try_ afterParts 1000000000) with
      | some c =>
        -- A question about a large file takes as long as the file itself.
        improve g' afterParts c false [] (if g.want.used > 20000 then 0 else 2)
        -- The whole at once can be better for a small script, and takes too long for a large one.
        if first.size < 1500 then whole
      | none => whole
      -- A script that only prints can get shorter, too.
      if let some (_, view) := printer.bind viewOfSource then
        if let some (g, first) := g.start naming view then
          if first.size < (← get).best.val.length * 5 / 4 then improve g naming first false [] 2
      -- The other liberties are for scripts of which the check wants more.
      let after ← get
      if after.best.val.length < before.best.val.length || after.noes == before.noes then return ()

end

/-- The best script for a part of another one, which is a search of its own. So what the check refuses is found where it is, and not in the whole. -/
def solvePart {Given : Type} (prepare : Source → Given) (passes : Given → Source → Bool) (work : Work) (answers : Bool) (steps fuel : Nat) (effort : Effort) (p : Piece) : Solved :=
  -- Its variables need names that a script can have.
  let view := named p.script { properties := .none }
  let src := print view
  -- Most parts are shorter as their answers, and nothing is asked about them.
  let it : Thunk Given := .mk fun _ => prepare src
  let make (lib : Liberties) : Goal :=
    { page := .print, lib, want := p.want, fuel, effort, work, length := (print p.script).length, steps := some steps
      useful := if answers then p.printed.getD 1000000000 else 1000000000 }
  let act : Ask (fun out => passes it.get out) src Unit := withLiberties make view
  solvedAs src (act.run { best := default, left := 16 }).2.best.val view fuel

/-- The best script for a page that a limited number of questions finds. The check looks at the given script once (`prepare`), and then says of others whether they pass.
`shown` is what the given one shows, when the page ends. Without `answers` no script only prints that. -/
def best {Given : Type} (page : Quick.Page) (prepare : Source → Given) (passes : Given → Source → Bool) (it : Given) (shown : Option Shown) (src : Source) (work : Work := {})
    (answers : Bool := true) : Checked (passes it) src :=
  let printers := if answers then computed shown else []
  let act : Ask (passes it) src Unit := do
    firstOf printers
    let isPrinted := (← get).best.val.length < src.length
    let some (_, view) := viewOfSource src | return ()
    let page := match page with
      | .button .. => visitFor view
      | p => p
    let want := Quick.run page 20000000 view
    let isKnown := (want.ending matches .normal | .threw _) && want.early.isEmpty && (match page with | .print => entriesOf shown == some want.shown.toList | .button .. => true)
    if isKnown then
      let joined := if page matches .print then byParts want view answers (solvePart prepare passes work answers) else none
      -- The whole may do twice what the given one does, and where that is much, an eighth more: the machine needs half a minute for 100000 calls.
      let fuel := want.used + (if want.used > 50000 then want.used / 8 else want.used) + 1000
      let before := (← get).best.val.length
      withLiberties (fun lib => { page, lib, want, fuel, work, length := src.length }) view joined (if isPrinted then printers.head? else none)
      -- The search has begun with the simple form, so the proposals are hardly ever shorter than what it found, and for a large file they take a minute.
      if src.length > 20000 && (← get).best.val.length < before then return ()
    firstOf (proposals src)
  (act.run { best := default, left := 40 }).2.best

end Minify.Search
