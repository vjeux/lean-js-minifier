import Minify.Run.ClickCheck

/-!
# Finding a certificate

Makes the states of a page with a button, and the tables that `Click.verify` checks. Nothing here is trusted (spec 001 DEC-3).

A state is a copy of what a script has in memory, without the cells that nothing leads to, numbered in the order in which they are reached. So two states that differ in
addresses and garbage alone have the same copy. Some clicks are tried first. If a state comes back, the list of states is complete. If the last three are the same but for
some Numbers or Strings, these become unknowns: "the count is some Number". A click from that state then says what the next values are, as terms.
-/

namespace Minify.Search

open Ecma Ecma.Machine EcmaEngine Minify.Click Facts

/-- Where the Symbols of unknowns begin: no store has as many cells. -/
def base : Nat := 2 ^ 40

/-- Where those of terms begin. -/
def termBase : Nat := 2 ^ 41

/-! ## Copies -/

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

/-- The copy of a state, and where its cells are. -/
def copy (a : State) : Option (State × Exact.Table) :=
  let σ := a.store
  let (order, number) := reach σ (a.frames.flatMap Frame.refs ++ a.context ++ [a.agent])
  -- The cells that nothing leads to come after the others, so that every cell has a number.
  let rest := (List.range σ.size).filter fun r => number[r]? == some none
  let all := order ++ rest.toArray
  let to := all.toList.zipIdx.foldl (fun (to : Array Nat) (r, i) => to.set! r i) (.replicate σ.size 0)
  let t : Exact.Table := ⟨to, all⟩
  if h : t.goesBack σ.size = true then
    let F := t.filling σ.size h asTheyAre
    some ({ a with frames := a.frames.map F.frame, context := a.context.map F.addr, agent := F.addr a.agent, store := storeOf ((order.toList.filterMap σ.cell?).map (moved F)) },
      ⟨order, number.map fun n => n.getD order.size⟩)
  else none

variable {p : EcmaEngine.Profile}

def ofConf (c : Conf p) : State := ⟨c.frames, c.context, c.agent, c.store, c.host.ledger.causes, c.host.ledger.current⟩

def ofSmall {K : Knowledge sorts} (c : Small p K) : State := ⟨c.frames, c.context, c.agent, c.store, c.host.causes, c.host.current⟩

def isSame (a b : State) : Bool :=
  decide (a.frames = b.frames) && decide (a.context = b.context) && decide (a.agent = b.agent) && decide (a.store = b.store) && decide (a.causes = b.causes) &&
    decide (a.current = b.current)

/-! ## What differs between some states -/

/-- The values of each unknown in some states, in their order. -/
abbrev Differs := StateT (Array (List (Val sorts))) Option

/-- The Symbol of the unknown that has these values. -/
def unknownFor (vs : List (Val sorts)) : Differs (Val sorts) := do
  let seen ← get
  match seen.findIdx? fun ws => decide (ws = vs) with
  | some i => return .sym (base + i)
  | none =>
    set (seen.push vs)
    return .sym (base + seen.size)

/-- All of some things, when they are the same. -/
def theSame {α : Type} [DecidableEq α] : List α → Differs α
  | [] => failure
  | a :: as => if as.all fun b => decide (b = a) then return a else failure

/-- Some lists of the same length, place by place. -/
def merged {α β : Type} (f : List α → Differs β) (xss : List (List α)) : Differs (List β) := do
  let n ← theSame (xss.map (·.length))
  (List.range n).mapM fun i => f (xss.filterMap (·[i]?))

partial def mergeVal (vs : List (Val sorts)) : Differs (Val sorts) := do
  match vs with
  | [] => failure
  | v :: ws =>
    if ws.all fun w => decide (w = v) then return v
    if vs.all fun | .num _ => true | _ => false then return ← unknownFor vs
    if vs.all fun | .str _ => true | _ => false then return ← unknownFor vs
    match v with
    | .completion .. =>
      let parts := vs.filterMap fun | .completion t a b => some (t, a, b) | _ => none
      if parts.length != vs.length then failure
      return .completion (← theSame (parts.map (·.1))) (← mergeVal (parts.map (·.2.1))) (← mergeVal (parts.map (·.2.2)))
    | .closure .. =>
      let parts := vs.filterMap fun | .closure a cs => some (a, cs) | _ => none
      if parts.length != vs.length then failure
      return .closure (← theSame (parts.map (·.1))) (← merged mergeVal (parts.map (·.2)))
    | .rest _ =>
      let parts := vs.filterMap fun | .rest cs => some cs | _ => none
      if parts.length != vs.length then failure
      return .rest (← merged mergeVal parts)
    | _ => failure

def mergeLanguage (vs : List (LanguageValue sorts)) : Differs (LanguageValue sorts) := do
  let some v := (← mergeVal (vs.map (·.val))).language? | failure
  return v

def mergeProperty (ps : List (Property sorts)) : Differs (Property sorts) := do
  match ps with
  | .data _ w e c :: _ =>
    let parts := ps.filterMap fun | .data v w' e' c' => if w' == w && e' == e && c' == c then some v else none | _ => none
    if parts.length != ps.length then failure
    return .data (← mergeLanguage parts) w e c
  | _ => theSame ps

def mergeBinding (bs : List (Binding sorts)) : Differs (Binding sorts) := do
  match bs with
  | .direct _ m s d :: _ =>
    let parts := bs.filterMap fun | .direct v m' s' d' => if m' == m && s' == s && d' == d then some v else none | _ => none
    if parts.length != bs.length then failure
    return .direct (← mergeLanguage parts) m s d
  | _ => theSame bs

def mergeFrame (fs : List (Frame sorts)) : Differs (Frame sorts) := do
  match fs with
  | .alg id pc _ d :: _ =>
    let parts := fs.filterMap fun | .alg id' pc' L d' => if id' == id && pc' == pc && d' == d then some L.toList else none | _ => none
    if parts.length != fs.length then failure
    return .alg id pc (← merged mergeVal parts).toArray d
  | _ => theSame fs

def mergeCell (cs : List Cell) : Differs Cell := do
  let kind ← theSame (cs.map (·.kind))
  let fields ← merged (fun ps => do return (← theSame (ps.map (·.1)), ← mergeVal (ps.map (·.2)))) (cs.map (·.fields))
  let elems ← merged mergeVal (cs.map (·.elems.toList))
  let props ← merged (fun ps => do return (← theSame (ps.map (·.1)), ← mergeProperty (ps.map (·.2)))) (cs.map (·.props.toList))
  let bindings ← merged (fun ps => do return (← theSame (ps.map (·.1)), ← mergeBinding (ps.map (·.2)))) (cs.map (·.bindings.toList))
  let suspended ← merged mergeFrame (cs.map (·.suspended))
  return cellOf kind fields elems props bindings suspended

/-- One state for some, with unknowns where they differ. -/
def mergeState (xs : List State) : Differs State := do
  let n ← theSame (xs.map (·.store.size))
  let cells ← (List.range n).mapM fun r => mergeCell (xs.filterMap fun x => x.store.cell? r)
  return { frames := ← merged mergeFrame (xs.map (·.frames)), context := ← theSame (xs.map (·.context)), agent := ← theSame (xs.map (·.agent)), store := storeOf cells
           causes := ← theSame (xs.map (·.causes)), current := ← theSame (xs.map (·.current)) }

/-- What is known of an unknown that had these values. -/
def shapeOf : List (Val sorts) → Shape
  | .str s :: vs => .string (vs.foldl (fun n v => match v with | .str t => max n ((model .v8).strLength t) | _ => n) ((model .v8).strLength s))
  | _ => .number

/-! ## What the unknowns are in the next state -/

/-- For each unknown its value, as far as it was found. -/
abbrev Solves := StateT (Array (Option (Val sorts))) Option

partial def solveVal (v w : Val sorts) : Solves Unit := do
  match v, w with
  | .sym r, w =>
    if (r : Nat) < base then
      if decide (w = .sym r) then return else failure
    else modify fun found => found.set! (r - base) (some w)
  | .completion _ a b, .completion _ a' b' => solveVal a a'; solveVal b b'
  | .closure _ vs, .closure _ ws | .rest vs, .rest ws => for (v, w) in vs.zip ws do solveVal v w
  | .prop _ k, .prop _ k' => solveVal k k'
  | _, _ => return

def solveFrame : Frame sorts → Frame sorts → Solves Unit
  | .alg _ _ L _, .alg _ _ L' _ => do for (v, w) in L.toList.zip L'.toList do solveVal v w
  | _, _ => return

def solveState (a b : State) : Solves Unit := do
  if a.store.size != b.store.size || a.frames.length != b.frames.length then failure
  for (f, g) in a.frames.zip b.frames do solveFrame f g
  for r in List.range a.store.size do
    let (some c, some d) := (a.store.cell? r, b.store.cell? r) | failure
    for (v, w) in c.fields.zip d.fields do solveVal v.2 w.2
    for (v, w) in c.elems.toList.zip d.elems.toList do solveVal v w
    for (v, w) in c.props.toList.zip d.props.toList do
      match v.2, w.2 with
      | .data v _ _ _, .data w _ _ _ => solveVal v.val w.val
      | _, _ => pure ()
    for (v, w) in c.bindings.toList.zip d.bindings.toList do
      match v.2, w.2 with
      | .direct v _ _ _, .direct w _ _ _ => solveVal v.val w.val
      | _, _ => pure ()
    for (f, g) in c.suspended.zip d.suspended do solveFrame f g

/-! ## Terms -/

def code : Op → Nat
  | .sum => termBase
  | .text => termBase + 1
  | .concat => termBase + 2

/-- An operation and its arguments in a value, where no Symbol stands for it yet. -/
partial def asked? : Val sorts → Option (Op × List (Val sorts))
  | .closure a vs => [Op.sum, .text, .concat].findSome? fun op => if a == code op then some (op, vs) else none
  | .completion _ v w => asked? v <|> asked? w
  | _ => none

def step (P : Prog) {K : Knowledge sorts} (c : Small p K) : StepResult (Page.M p) (unknownHost (Page.M p) K) :=
  match Knowledge.call (M := Page.M p) K (summaries p) P c with
  | some c => .next c
  | none => Knowledge.step (M := Page.M p) K P (unknownHost (Page.M p) K) c

/-- The same knowledge, where what has no Symbol yet says what was asked. -/
def asking (K : Knowledge sorts) : Knowledge sorts := { K with make := fun op vs => K.make op vs <|> some (.closure (code op) vs) }

/-- The same configuration, for a run that knows something else. -/
def knowing {K : Knowledge sorts} (K' : Knowledge sorts) (c : Small p K) : Small p K' := ⟨c.frames, c.context, c.agent, c.store, c.host, c.steps⟩

/-- Whether the next call has a summary, whose result has no Symbol yet. -/
def callsForTerm (P : Prog) {K : Knowledge sorts} (c : Small p K) : Bool :=
  (Knowledge.call (M := Page.M p) K (summaries p) P c).isNone && (Knowledge.call (M := Page.M p) (asking K) (summaries p) P (knowing (asking K) c)).isSome

/-- Runs until the page waits, or something has no Symbol yet. -/
partial def runUntil (P : Prog) {K : Knowledge sorts} (c : Small p K) : (budget : Nat) → Small p K × Bool × Nat
  | 0 => (c, false, 0)
  | n + 1 => if callsForTerm P c then (c, false, n + 1) else match step P c with
    | .next c => runUntil P c n
    | .needs _ _ => (c, true, n)
    | _ => (c, false, n)

/-- The state after a click, and the terms that were computed on the way. `terms` were there before. -/
partial def runTerms (P : Prog) (budget : Nat) (us : List (Nat × Shape)) (terms : List (Term sorts)) (a : State) : Option (List (Term sorts) × State × List (Said sorts)) := do
  let K ← knownWith p us terms
  let .needs _ f := Knowledge.step (M := Page.M p) K P (unknownHost (Page.M p) K) (a.small K) | none
  go budget terms K (← f true)
where
  go (budget : Nat) (terms : List (Term sorts)) (K : Knowledge sorts) (c : Small p K) : Option (List (Term sorts) × State × List (Said sorts)) := do
    let (c, waits, left) := runUntil P c budget
    if waits then return (terms, ofSmall c, c.host.log)
    if left == 0 then none
    let .next d := step P (knowing (asking K) c) | none
    let .alg _ _ L _ :: _ := d.frames | none
    let (op, vs) ← L.toList.findSome? asked?
    let shape ← op.shape (← Knowledge.shapesOf (M := Page.M p) K vs)
    let terms := terms ++ [⟨termBase + 16 + terms.length, op, vs, shape⟩]
    let K ← knownWith p us terms
    go left terms K (knowing K c)

/-! ## The list of states -/

/-- A place for the last states of a page, if they are the same but for some values, with these in the first of them. -/
def widen (P : Prog) (budget : Nat) (xs : List (State × State)) (next : Nat) : Option (Place × Values) := do
  let both : Differs (State × State) := do return (← mergeState (xs.map (·.1)), ← mergeState (xs.map (·.2)))
  let ((a, b), seen) ← both.run #[]
  let first ← seen.toList.mapM fun vs => vs.head?.bind Val.language?
  tries 3 a b first (seen.toList.zipIdx.map fun (vs, i) => (base + i, shapeOf vs))
where
  tries : Nat → State → State → Values → List (Nat × Shape) → Option (Place × Values)
    | 0, _, _, _, _ => none
    | n + 1, a, b, first, us => do
      let (terms, a', log) ← runTerms (p := p) P budget us [] a
      let (terms, b', log') ← runTerms (p := p) P budget us terms b
      if log ≠ log' then none
      let (a', ta) ← copy a'
      let (b', tb) ← copy b'
      let solved : Solves Unit := do solveState a a'; solveState b b'
      let (_, found) ← solved.run (.replicate us.length none)
      let values ← found.toList.mapM fun v => v.bind Val.language?
      let K ← knownWith p us terms
      -- A String can be longer then than was guessed.
      let shapes := (us.zip values).map fun (u, v) => match u.2, Knowledge.shapeOf (M := Page.M p) K v.val with
        | .string n, some (.string m) => (u.1, .string (max n m))
        | _, _ => u
      if shapes = us then return (⟨us, terms, a, b, next, ta, tb, values⟩, first) else tries n a b first shapes

/-- Clicks from the last state of the list until a state comes back or the last three become one, `most` times at most. -/
def close (P : Prog) (budget : Nat) : (most : Nat) → Array (State × State) → Array Place → Option (Array Place × Option Values)
  | 0, _, _ => none
  | n + 1, states, places => do
    let j := states.size - 3
    let wide := if states.size ≥ 3 then widen (p := p) P budget (states.toList.drop j) j else none
    match wide with
    | some (x, first) =>
      let before := places.take j
      match before.back? with
      | some y => return ((before.pop.push { y with values := first }).push x, none)
      | none => return (#[x], some first)
    | none =>
      let (a, b) ← states.back?
      let (a', ta) ← copy (ofSmall (← clicked (p := p) P budget (knownIn p []) a))
      let (b', tb) ← copy (ofSmall (← clicked (p := p) P budget (knownIn p []) b))
      match states.findIdx? fun s => isSame s.1 a' && isSame s.2 b' with
      | some i => return (places.push ⟨[], [], a, b, i, ta, tb, []⟩, none)
      | none => close P budget n (states.push (a', b')) (places.push ⟨[], [], a, b, states.size, ta, tb, []⟩)

/-- A certificate for two scripts, if one is found within `most` clicks. -/
def certify (P : Prog) (budget most : Nat) (c d : Conf p) : Option Certificate := do
  let (a, ta) ← copy (ofConf (← comesTo P budget c))
  let (b, tb) ← copy (ofConf (← comesTo P budget d))
  let (places, first) ← close (p := p) P budget most #[(a, b)] #[]
  return ⟨places, 0, ta, tb, first.getD []⟩

end Minify.Search
