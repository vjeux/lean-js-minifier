import Minify.Search.Separate

/-!
# The best script that passes the check

The quick evaluator finds short scripts, and the check of the page decides about them (spec 040 FR4). It is asked as few times as possible: about the shortest script
first, and when it says no, about some on the way to that one. Then the search goes on from the shortest one that passed, without the step that was refused.

What comes out carries the answer of the check, so the theorem of a page needs to know nothing of what is done here.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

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
  let (_, trace) := explore g naming g.limit from_ banned ((← get).best.val.length * 2)
  -- The machine would refuse what does too much.
  let row := (trace.filter fun c => c.work ≤ g.mostWork + g.mostWork / 50).toArray
  let some first := row[0]? | return ()
  if first.text.length ≥ (← get).best.val.length then return ()
  if ← ask first.text then return ()
  if rounds == 0 || (← get).left == 0 || row.size ≤ 1 then return ()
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


/-- The best script for a page that a limited number of questions finds. `shown` is what the given one shows, when the page ends. Without `answers` no script only prints
that. -/
def best (page : Quick.Page) (is : Source → Bool) (shown : Option Shown) (src : Source) (work : Work := {}) (answers : Bool := true) : Checked is src :=
  let printers := if answers then computed shown else []
  let act : Ask is src Unit := do
    firstOf printers
    let isPrinted := (← get).best.val.length < src.length
    let some (_, view) := viewOfSource src | return ()
    let page := match page with
      | .button .. => visitFor view
      | p => p
    let want := Quick.run page 20000000 view
    let isKnown := (want.ending matches .normal | .threw _) && want.early.isEmpty && (match page with | .print => linesOf shown == some want.shown.toList | .button .. => true)
    if isKnown then
      for lib in liberties do
        let g : Goal := { page, lib, want, fuel := want.used * 2 + 1000, work, length := src.length }
        let naming : Naming := { properties := .only (ownNames g (resolve view).1) }
        if let some (g, first) := g.start naming view then
          let before ← get
          let first := if first.size < large then first else swept g naming first
          match byParts g view answers with
          | some joined =>
            -- A question about a large file takes as long as the file itself.
            improve g afterParts joined false [] (if want.used > 20000 then 0 else 2)
            -- The whole at once can be better for a small script, and takes too long for a large one.
            if first.size < 1500 then improve g naming first false [] 6
          | none => improve g naming first false [] 6
          -- A script that only prints can get shorter, too.
          for out in if isPrinted then printers.take 1 else [] do
            if let some (_, view) := viewOfSource out then
              if let some (g, first) := g.start naming view then
                if first.size < (← get).best.val.length * 5 / 4 then improve g naming first false [] 2
          -- The other liberties are for scripts of which the check wants more.
          let after ← get
          if after.best.val.length < before.best.val.length || after.noes == before.noes then return ()
    firstOf (proposals src)
  (act.run { best := default, left := 40 }).2.best

end

end Minify.Search
