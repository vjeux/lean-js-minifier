import Minify.Run.Waiting

/-!
# Copies of a page's states

A copy of a state has the cells that something leads to, numbered in the order in which they are reached. So two states that differ in addresses and garbage alone have the same
copy. Two copies that are the same but for some Numbers and Strings have the same `Content.rest`. Nothing here is trusted (spec 001 DEC-3).
-/

namespace Minify.Search

open Ecma Ecma.Machine EcmaEngine Facts

/-- Where the Symbols of unknowns begin: no store has as many cells. -/
def base : Nat := 2 ^ 40

/-- Where those of terms begin. -/
def termBase : Nat := 2 ^ 41

/-! ## Cells -/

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

/-- A cell with these parts. -/
def cellOf (kind : Name) (fields : List (Name × Val sorts)) (elems : List (Val sorts)) (props : List (Key sorts × Property sorts)) (bindings : List (Text × Binding sorts))
    (suspended : List (Frame sorts)) : Cell :=
  let elems := Row.ofList elems
  { kind, fields, before := elems.before, last := elems.last, props := props.foldl (fun ps p => ps.set p.1 p.2) .empty
    bindings := bindings.foldl (fun ps p => ps.set p.1 p.2) .empty, suspended }

/-- A cell with its addresses changed. -/
def moved (F : Filling sorts) (c : Cell) : Cell :=
  cellOf c.kind (F.fields c.fields) (c.elems.toList.map F.val) (c.props.toList.map fun p => (F.key p.1, F.property p.2)) (c.bindings.toList.map fun p => (p.1, F.binding p.2))
    (c.suspended.map F.frame)

/-- A store with these cells. -/
def storeOf (cells : List Cell) : EcmaEngine.Store := cells.foldl (fun (σ : EcmaEngine.Store) c => (σ.add c).2) (.of (n := 0) (.of .leaf))

/-- The Symbols of unknowns stay what they are. -/
def asTheyAre (r : Ref) : Option (LanguageValue sorts) := if (r : Nat) < base then none else some ⟨.sym r, rfl⟩

/-! ## States -/

variable {p : EcmaEngine.Profile}

/-- How what the host of a page keeps is copied. -/
structure Copies (W : Watch p) where
  /-- the addresses in it -/
  refs : W.Kept → List Ref
  /-- the same with its addresses changed, where nothing has been logged -/
  moved : Filling sorts → W.Kept → W.Kept
  /-- what the host of a run with unknowns would keep in the place of the page's host -/
  taken : W.page.H.State → W.Kept

variable {W : Watch p}

/-- The copy of a state, and where its cells are in the state. -/
def copy (C : Copies W) (a : W.State) : Option (W.State × Exact.Table) :=
  let σ := a.store
  let (order, number) := reach σ (a.frames.flatMap Frame.refs ++ a.context ++ a.agent :: C.refs a.host)
  -- The cells that nothing leads to come after the others, so that every cell has a number.
  let rest := (List.range σ.size).filter fun r => number[r]? == some none
  let all := order ++ rest.toArray
  let to := all.toList.zipIdx.foldl (fun (to : Array Nat) (r, i) => to.set! r i) (.replicate σ.size 0)
  let t : Exact.Table := ⟨to, all⟩
  if h : t.goesBack σ.size = true then
    let F := t.filling σ.size h asTheyAre
    some ({ frames := a.frames.map F.frame, context := a.context.map F.addr, agent := F.addr a.agent, store := storeOf ((order.toList.filterMap σ.cell?).map (moved F))
            host := C.moved F a.host },
      ⟨order, number.map fun n => n.getD order.size⟩)
  else none

/-- The page as a state. -/
def ofConf (C : Copies W) (c : W.Conf) : W.State := ⟨c.frames, c.context, c.agent, c.store, C.taken c.host⟩

/-- A run with unknowns as a state. -/
def ofSmall {K : Knowledge sorts} {agent : Ref} (c : W.Small K agent) : W.State := ⟨c.frames, c.context, c.agent, c.store, c.host⟩

/-! ## What is in a state -/

/-- What is in some states: their Numbers and Strings, known or not, in their order; the values that are compared as they are; and a number that stands for everything else. -/
structure Content where
  scalars : Array (Val sorts) := #[]
  fixed : Array (Val sorts) := #[]
  rest : UInt64 := 0

namespace Content

def tag (c : Content) (n : Nat) : Content := { c with rest := mixHash c.rest (hash n) }

/-- With one more value. `isText` says which unknowns are Strings. -/
partial def add (isText : Ref → Bool) (c : Content) : Val sorts → Content
  | v@(.num _) => { c.tag 1 with scalars := c.scalars.push v }
  | v@(.str _) => { c.tag 2 with scalars := c.scalars.push v }
  | v@(.sym r) => if (r : Nat) < base then (c.tag 3).tag r else { c.tag (if isText r then 2 else 1) with scalars := c.scalars.push v }
  | .undefined => c.tag 4
  | .null => c.tag 5
  | .bool b => c.tag (if b then 6 else 7)
  | .obj r => (c.tag 8).tag r
  | .list r => (c.tag 9).tag r
  | .record r => (c.tag 10).tag r
  | .enum e => (c.tag 11).tag e
  | .alg a => (c.tag 12).tag a
  | .completion t v w => (((c.tag 13).tag t).add isText v).add isText w
  | .closure a vs => vs.foldl (add isText) (((c.tag 14).tag a).tag vs.length)
  | .rest vs => vs.foldl (add isText) ((c.tag 15).tag vs.length)
  | .node t n => ((c.tag 16).tag t).tag (match n with | .node id .. => id | _ => 0)
  | .absent => c.tag 17
  | v => { c.tag 18 with fixed := c.fixed.push v }

def addFrame (isText : Ref → Bool) (c : Content) : Frame sorts → Content
  | .alg id pc L d => L.foldl (add isText) ((((c.tag id).tag pc).tag d).tag L.size)
  | .resumed r d => (c.tag r).tag d

def addKey (c : Content) : Key sorts → Content
  | .str s => c.tag (strHash s)
  | .sym r => c.tag r

def addCell (isText : Ref → Bool) (c : Content) (x : Cell) : Content := Id.run do
  let mut c := c.tag x.kind
  for (f, v) in x.fields do c := (c.tag f).add isText v
  for v in x.elems.toList do c := (c.tag 1).add isText v
  for (k, v) in x.props.toList do
    c := (c.tag 2).addKey k
    match v with
    | .data v w e d => c := (c.tag (w.toNat + 2 * e.toNat + 4 * d.toNat)).add isText v.val
    | .accessor g s e d => c := ((c.tag (8 + 2 * e.toNat + 4 * d.toNat)).add isText g.val).add isText s.val
  for (k, v) in x.bindings.toList do
    c := (c.tag 3).tag (strHash k)
    match v with
    | .direct v m s d => c := (c.tag (m.toNat + 2 * s.toNat + 4 * d.toNat)).add isText v.val
    | .uninitialized m s d => c := c.tag (8 + m.toNat + 2 * s.toNat + 4 * d.toNat)
    | .indirect m x => c := ((c.tag 16).add isText m).tag (strHash x)
  for f in x.suspended do c := c.addFrame isText f
  return c

def addState (isText : Ref → Bool) (c : Content) (a : W.State) : Content := Id.run do
  let mut c := c.tag a.agent
  for r in a.context do c := c.tag r
  for f in a.frames do c := c.addFrame isText f
  for r in List.range a.store.size do
    if let some x := a.store.cell? r then c := c.addCell isText x
  return c

end Content

/-! ## Other Numbers and Strings in a state

The same walk as that of `Content.add`, with the place of the next Number or String. -/

/-- What takes the place of the Numbers and Strings, by their places. -/
abbrev Put := StateM Nat

section
variable (g : Nat → Option (Val sorts))

def putScalar (v : Val sorts) : Put (Val sorts) := modifyGet fun i => ((g i).getD v, i + 1)

partial def putVal : Val sorts → Put (Val sorts)
  | v@(.num _) | v@(.str _) => putScalar g v
  | v@(.sym r) => if (r : Nat) < base then pure v else putScalar g v
  | .completion t v w => return .completion t (← putVal v) (← putVal w)
  | .closure a vs => return .closure a (← vs.mapM putVal)
  | .rest vs => return .rest (← vs.mapM putVal)
  | v => pure v

def putLanguage (v : LanguageValue sorts) : Put (LanguageValue sorts) := return ((← putVal g v.val).language?).getD v

def putFrame : Frame sorts → Put (Frame sorts)
  | .alg id pc L d => return .alg id pc (← L.mapM (putVal g)) d
  | f => pure f

def putCell (c : Cell) : Put Cell := do
  let fields ← c.fields.mapM fun p => return (p.1, ← putVal g p.2)
  let elems ← c.elems.toList.mapM (putVal g)
  let props ← c.props.toList.mapM fun (k, v) => match v with
    | .data v w e d => return (k, .data (← putLanguage g v) w e d)
    | .accessor a b e d => return (k, .accessor (← putLanguage g a) (← putLanguage g b) e d)
  let bindings ← c.bindings.toList.mapM fun (k, v) => match v with
    | .direct v m s d => return (k, .direct (← putLanguage g v) m s d)
    | .indirect m x => return (k, .indirect (← putVal g m) x)
    | b => return (k, b)
  return cellOf c.kind fields elems props bindings (← c.suspended.mapM (putFrame g))

def putState (a : W.State) : Put W.State := do
  let frames ← a.frames.mapM (putFrame g)
  let cells ← ((List.range a.store.size).filterMap a.store.cell?).mapM (putCell g)
  return { a with frames, store := storeOf cells }

end

end Minify.Search
