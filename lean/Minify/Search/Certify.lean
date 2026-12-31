import Minify.Run.ClickCheck

/-!
# Finding a certificate

Makes the states of a page with a button, and the tables that `Click.verify` checks. Nothing here is trusted (spec 001 DEC-3).

A state is a copy of what a script has in memory, without the cells that nothing leads to, numbered in the order in which they are reached. So two
states that differ in addresses and garbage alone have the same copy.
-/

namespace Minify.Search

open Ecma Ecma.Machine EcmaEngine Minify.Click Facts

/-- The addresses in a cell. -/
def refsOfCell (c : Cell) : List Ref :=
  c.fields.flatMap (fun p => p.2.refs) ++ c.elems.toList.flatMap Val.refs ++ c.props.toList.flatMap (fun p => p.1.val.refs ++ p.2.refs) ++
    c.bindings.toList.flatMap (fun p => p.2.refs) ++ c.suspended.flatMap Frame.refs

/-- The cells that can be reached, in the order in which they are, and the number of each. `none` where a cell is not reached. -/
partial def reach (σ : EcmaEngine.Store) (roots : List Ref) : Array Nat × Array (Option Nat) := Id.run do
  let mut order : Array Nat := #[]
  let mut number : Array (Option Nat) := .replicate σ.size none
  let add := fun (order : Array Nat) (number : Array (Option Nat)) (rs : List Ref) => Id.run do
    let mut order := order
    let mut number := number
    for r in rs do
      let r : Nat := r
      if number[r]? == some none then
        number := number.set! r (some order.size)
        order := order.push r
    return (order, number)
  (order, number) := add order number roots
  let mut i := 0
  while i < order.size do
    if let some c := σ.cell? order[i]! then (order, number) := add order number (refsOfCell c)
    i := i + 1
  return (order, number)

/-- A cell with its addresses changed. -/
def moved (F : Filling sorts) (c : Cell) : Cell :=
  let elems := Row.ofList (c.elems.toList.map F.val)
  { kind := c.kind
    fields := F.fields c.fields
    before := elems.before
    last := elems.last
    props := c.props.toList.foldl (fun ps p => ps.set (F.key p.1) (F.property p.2)) .empty
    bindings := c.bindings.toList.foldl (fun ps p => ps.set p.1 (F.binding p.2)) .empty
    suspended := c.suspended.map F.frame }

variable {p : EcmaEngine.Profile}

/-- The copy of a page that waits, with nothing logged yet, and where its cells are in the page. -/
def copy (c : Conf p) : Option (Conf p × Exact.Table) :=
  let σ : EcmaEngine.Store := c.store
  let frames : List (Frame sorts) := c.frames
  let (order, number) := reach σ (frames.flatMap Frame.refs ++ c.context ++ [c.agent])
  -- The cells that nothing leads to come after the others, so that every cell has a number.
  let rest := (List.range σ.size).filter fun r => number[r]? == some none
  let all := order ++ rest.toArray
  let to := all.toList.zipIdx.foldl (fun (to : Array Nat) (r, i) => to.set! r i) (.replicate σ.size 0)
  let t : Exact.Table := ⟨to, all⟩
  if h : t.goesBack σ.size = true then
    let F := t.filling σ.size h
    let store := order.foldl (fun (small : EcmaEngine.Store) r => match σ.cell? r with | some d => (small.add (moved F d)).2 | none => small)
      (.of (n := 0) (.of .leaf))
    let host := { c.host with ledger := { c.host.ledger with effects := [], errors := [] } }
    some (⟨frames.map F.frame, c.context.map F.addr, F.addr c.agent, store, host, 0⟩,
      ⟨order, number.map fun n => n.getD order.size⟩)
  else none

def sameStore (a b : EcmaEngine.Store) : Bool := decide (a = b)

/-- Whether two copies are the same. -/
def isSameCopy (a b : Conf p) : Bool :=
  sameFrames a.frames b.frames && decide (a.context = b.context) && decide (a.agent = b.agent) && sameStore a.store b.store &&
    decide (a.host.ledger.causes = b.host.ledger.causes) && decide (a.host.ledger.current = b.host.ledger.current)

/-- Clicks from the last state of the list until a state comes back, `most` times at most. -/
def close (P : Prog) (budget : Nat) : (most : Nat) → Array (Conf p × Conf p) → Array (Place p) → Option (Array (Place p))
  | 0, _, _ => none
  | n + 1, states, places => do
    let (a, b) ← states.back?
    let (a', ta) ← copy (← clicked P budget a)
    let (b', tb) ← copy (← clicked P budget b)
    match states.findIdx? fun s => isSameCopy s.1 a' && isSameCopy s.2 b' with
    | some i => return places.push ⟨a, b, i, ta, tb⟩
    | none => close P budget n (states.push (a', b')) (places.push ⟨a, b, states.size, ta, tb⟩)

/-- A certificate for two scripts, if a state comes back within `most` clicks. -/
def certify (P : Prog) (budget most : Nat) (c d : Conf p) : Option (Certificate p) := do
  let (a, ta) ← copy (← verify.comesTo P budget c)
  let (b, tb) ← copy (← verify.comesTo P budget d)
  return ⟨← close P budget most #[(a, b)] #[], 0, ta, tb⟩

end Minify.Search
