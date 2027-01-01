import Minify.Search.Names

/-!
# What an expression does

How often each variable is read and written, what the evaluation of an expression depends on and what it changes, and with that whether one expression can take the place
of another (spec 040 FR2 T5). It expects a script in which each variable has a name of its own (`resolve`).

Nothing here is trusted: getters, conversions that call a method, and errors aren't thought of. The check finds out where that matters.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

/-! ## Variables -/

/-- How each variable is used. -/
structure Usage where
  reads : Std.HashMap String Nat := {}
  /-- Assignments with `=`, declarations with a value, and parameters. -/
  writes : Std.HashMap String Nat := {}
  /-- `x+=1` and `x++`. Where the value is used, it is read, too. -/
  updates : Std.HashMap String Nat := {}
  /-- Variables of one function that stand in another one. -/
  captured : NameSet := {}

namespace Usage

def readsOf (u : Usage) (x : String) : Nat := u.reads.getD x 0
def writesOf (u : Usage) (x : String) : Nat := u.writes.getD x 0
def updatesOf (u : Usage) (x : String) : Nat := u.updates.getD x 0

/-- Whether a variable gets one value and keeps it. -/
def isConst (u : Usage) (x : String) : Bool := u.writesOf x ≤ 1 && u.updatesOf x == 0

structure State extends Usage where
  /-- The function in which a variable was seen first. -/
  homes : Std.HashMap String Nat := {}
  here : Nat := 0
  count : Nat := 0

abbrev U := StateM State

def seen (x : String) : U Unit := modify fun s =>
  match s.homes[x]? with
  | none => { s with homes := s.homes.insert x s.here }
  | some h => if h == s.here then s else { s with captured := s.captured.insert x }

def plus (m : Std.HashMap String Nat) (x : String) (n : Nat) : Std.HashMap String Nat := m.insert x (m.getD x 0 + n)

def read (x : String) : U Unit := do seen x; modify fun s => { s with reads := plus s.reads x 1 }
def write (x : String) (n : Nat := 1) : U Unit := do seen x; modify fun s => { s with writes := plus s.writes x n }
def update (x : String) : U Unit := do seen x; modify fun s => { s with updates := plus s.updates x 1 }

def inFunction (u : U Unit) : U Unit := do
  let here := (← get).here
  modify fun s => { s with count := s.count + 1, here := s.count + 1 }
  u
  modify fun s => { s with here }

mutual
partial def visit (_ : Unit) : Visit U where
  expr e := do expr e; return e
  stmt s := do stmt s; return s
  stmts ss := do ss.forM stmt; return ss
  target
    | .name x => do write x; return .name x
    | e => (visit ()).inExpr e

partial def func (f : Func) : U Unit := inFunction do
  let (given, locals) := f.params.splitAt (f.params.length - localsOf f)
  discard ((visit ()).func { f with params := given, body := [] })
  slots locals
  f.body.forM stmt

partial def class_ (c : Class) : U Unit := do
  c.name.forM write
  c.extends_.forM expr
  for m in c.elements do
    match m with
    | .method _ k _ f => discard ((visit ()).key k); func f
    | .field _ k init => discard ((visit ()).key k); inFunction (init.forM expr)
    | .block ss => inFunction (ss.forM stmt)

partial def expr (e : Expr) (isVoid : Bool := false) : U Unit := do
  match e with
  | .name x => read x
  | .assign (some _) (.target (.name x)) e =>
    update x
    unless isVoid do read x
    expr e
  | .update _ _ (.name x) =>
    update x
    unless isVoid do read x
  | .seq (e :: es) => seq e es isVoid
  | .cond c a b => expr c; expr a isVoid; expr b isVoid
  | .binary op a b => expr a; expr b (isVoid && (op == .and || op == .or || op == .coalesce))
  | .func f => f.name.forM write; func f
  | .class_ c => class_ c
  | .object ps =>
    for p in ps do
      match p with
      | .value k e => discard ((visit ()).key k); expr e
      | .method k _ f => discard ((visit ()).key k); func f
      | .spread e => expr e
  | e => discard ((visit ()).inExpr e)

partial def seq (e : Expr) (es : List Expr) (isVoid : Bool) : U Unit := do
  match es with
  | [] => expr e isVoid
  | f :: fs => expr e true; seq f fs isVoid

partial def slots (ds : List Slot) : U Unit := do
  for d in ds do
    match d with
    | .slot (.target (.name x)) none => seen x
    | d => discard ((visit ()).slots [d])

partial def stmt (s : Stmt) : U Unit := do
  match s with
  | .expr e => expr e true
  | .for_ start test step body =>
    start.forM stmt
    test.forM expr
    step.forM (expr · true)
    stmt body
  | .decl _ ds => slots ds
  | .func f => f.name.forM write; func f
  | .class_ c => class_ c
  | .forIn start _ _ | .forOf _ start _ _ =>
    -- These are written once more in each round.
    (match start with | .decl _ p _ | .assign p => patternNames p).forM (write · 1)
    discard ((visit ()).inStmt s)
  | .importFrom ns _ _ => (ns.default_.toList ++ ns.all.toList ++ ((ns.some_.map fun xs => xs.map (·.2)).getD [])).forM (write · 2)
  | .exportNames names none _ => names.forM fun (x, _) => do read x; write x 2
  | .exportDecl s | .exportDefault s =>
    (varNames [s] ++ lexicalNames [s]).forM fun x => do read x; write x 2
    stmt s
  | s => discard ((visit ()).inStmt s)
end

def ofScript (ss : Script) : Usage := ((ss.forM stmt).run {}).2.toUsage

end Usage

/-! ## Effects -/

/-- What the evaluation of an expression does, without the bodies of the functions in it. -/
structure Effect where
  /-- It calls something, which can do anything. -/
  calls : Bool := false
  /-- It reads or writes properties. -/
  readsMemory : Bool := false
  writesMemory : Bool := false
  /-- It makes an object, which is another one each time. -/
  makes : Bool := false
  reads : List String := []
  writes : List String := []
deriving Inhabited

def Effect.and (a b : Effect) : Effect :=
  { calls := a.calls || b.calls, readsMemory := a.readsMemory || b.readsMemory, writesMemory := a.writesMemory || b.writesMemory, makes := a.makes || b.makes,
    reads := a.reads ++ b.reads, writes := a.writes ++ b.writes }

/-- Whether it changes nothing. -/
def Effect.isPure (a : Effect) : Bool := !a.calls && !a.writesMemory && a.writes.isEmpty

namespace Effect

abbrev E := StateM Effect

def also (a : Effect) : E Unit := modify (·.and a)

mutual
partial def visit (_ : Unit) : Visit E where
  expr e := do expr e; return e
  stmt s := do also { calls := true }; return s
  stmts ss := do also { calls := true }; return ss
  target
    | .name x => do also { writes := [x] }; return .name x
    | e => do
      discard ((visit ()).inExpr e)
      also { writesMemory := true }
      return e

partial def expr (e : Expr) : E Unit := do
  match e with
  | .name x => also { reads := [x] }
  | .func _ => also { makes := true }
  | .regex _ => also { makes := true }
  | .class_ c =>
    also { makes := true }
    c.extends_.forM expr
    for m in c.elements do
      match m with
      | .method _ k _ _ | .field false k _ => discard ((visit ()).key k)
      | _ => also { calls := true }
  | .object ps =>
    also { makes := true }
    for p in ps do
      match p with
      | .value k e => discard ((visit ()).key k); expr e
      | .method k _ _ => discard ((visit ()).key k)
      | .spread e => expr e; also { readsMemory := true }
  | e =>
    match e with
    | .assign (some _) (.target (.name x)) _ | .update _ _ (.name x) => also { reads := [x] }
    | .assign (some _) _ _ | .update .. | .member .. => also { readsMemory := true }
    | .assign _ (.object ..) _ | .assign _ (.array ..) _ => also { readsMemory := true, calls := true }
    | .array is => also { makes := true, readsMemory := is.any fun | .spread _ => true | _ => false }
    | .call .. | .new .. | .tagged .. | .yield _ | .yieldAll _ | .await _ => also { calls := true, makes := true }
    | .unary .delete _ => also { writesMemory := true }
    | .hasPrivate .. => also { readsMemory := true }
    | _ => pure ()
    discard ((visit ()).inExpr e)
end

end Effect

def effectOf (e : Expr) : Effect := ((Effect.expr e).run {}).2

/-- Whether it makes no difference which of two comes first. -/
def commute (u : Usage) (a b : Effect) : Bool := half a b && half b a && !(a.calls && b.calls)
where
  half (a b : Effect) : Bool :=
    !(a.calls && (b.readsMemory || b.writesMemory || b.reads.any (fun x => u.captured.contains x && !u.isConst x) || b.writes.any u.captured.contains)) &&
    !(a.writesMemory && (b.readsMemory || b.writesMemory)) &&
    !(a.writes.any fun x => b.reads.contains x || b.writes.contains x)

/-- Whether an expression has the same value whenever it is evaluated, and none of its values can be told from another. -/
def isTimeless (u : Usage) (e : Expr) : Bool :=
  let a := effectOf e
  a.isPure && !a.readsMemory && !a.makes && a.reads.all u.isConst

/-! ## Names in a tree -/

mutual
partial def occursVisit (x : String) : Visit (StateM Nat) where
  expr e := do occursExpr x e; return e
  stmt s := do occursStmt x s; return s
  stmts ss := do ss.forM (occursStmt x); return ss
  target e := do occursExpr x e; return e
partial def occursExpr (x : String) (e : Expr) : StateM Nat Unit := do
  match e with
  | .name y => if x == y then modify (· + 1)
  | e => discard ((occursVisit x).inExpr e)
partial def occursStmt (x : String) (s : Stmt) : StateM Nat Unit := discard ((occursVisit x).inStmt s)
end

mutual
partial def namesVisit (_ : Unit) : Visit (StateM NameSet) where
  expr e := do namesExpr e; return e
  stmt s := do namesStmt s; return s
  stmts ss := do ss.forM namesStmt; return ss
  target e := do namesExpr e; return e
partial def namesExpr (e : Expr) : StateM NameSet Unit := do
  match e with
  | .name x => modify (·.insert x)
  | e => discard ((namesVisit ()).inExpr e)
partial def namesStmt (s : Stmt) : StateM NameSet Unit := discard ((namesVisit ()).inStmt s)
end

/-- All names in some statements. Who asks for many of them asks this once. -/
def namesIn (ss : List Stmt) : NameSet := ((ss.forM namesStmt).run {}).2

/-- How often a name stands in an expression, its functions included. -/
def occurs (x : String) (e : Expr) : Nat := ((occursExpr x e).run 0).2
def occursIn (x : String) (ss : List Stmt) : Nat := ((ss.forM (occursStmt x)).run 0).2

mutual
partial def substVisit (to : String → Option Expr) : Visit Id where
  expr := subst to
  stmt := substStmt to
  stmts ss := ss.map (substStmt to)
  target
    | .name x => .name x
    | e => (substVisit to).inExpr e
/-- An expression with others in place of names, where these are read. -/
partial def subst (to : String → Option Expr) (e : Expr) : Expr :=
  match e with
  | .name x => (to x).getD e
  | e => (substVisit to).inExpr e
partial def substStmt (to : String → Option Expr) (s : Stmt) : Stmt := (substVisit to).inStmt s
end

mutual
/-- Another variable for one, wherever it stands. -/
partial def mergeVisit (x y : String) : Visit Id where
  expr := mergeExpr x y
  stmt := mergeStmt x y
  stmts ss := ss.map (mergeStmt x y)
  target := mergeExpr x y
partial def mergeExpr (x y : String) (e : Expr) : Expr :=
  match e with
  | .name z => if z == x then .name y else e
  | e => (mergeVisit x y).inExpr e
partial def mergeStmt (x y : String) (s : Stmt) : Stmt :=
  match s with
  | .func f => .func { (mergeVisit x y).func f with name := f.name.map fun z => if z == x then y else z }
  | .class_ c => .class_ { (mergeVisit x y).class_ c with name := c.name.map fun z => if z == x then y else z }
  | s => (mergeVisit x y).inStmt s
end

/-! ## Putting an expression where a variable is read next -/

/-- Where the search for the next read of a variable is. -/
inductive Progress where
  | waiting
  | done
  /-- Something comes before that can't be passed. -/
  | stuck
deriving BEq, Inhabited

/-- What is put where `x` is read. -/
structure Move where
  x : String
  by_ : Expr
  effect : Effect
  /-- Whether it has to be evaluated, and once. -/
  mustRun : Bool
  /-- Whether it can go into a function that is called later. -/
  isTimeless : Bool
  usage : Usage

def Move.of (u : Usage) (x : String) (by_ : Expr) : Move :=
  let effect := effectOf by_
  { x, by_, effect, mustRun := !effect.isPure, isTimeless := Minify.Search.isTimeless u by_, usage := u }

namespace Move

abbrev Put := StateM Progress

/-- Something is evaluated that isn't `x`. -/
def pass (m : Move) (a : Effect) : Put Unit := modify fun
  | .waiting => if commute m.usage m.effect a && !a.reads.contains m.x && !a.writes.contains m.x then .waiting else .stuck
  | p => p

mutual

partial def visit (m : Move) : Visit Put where
  expr := expr m
  stmt s := do set Progress.stuck; return s
  stmts ss := do set Progress.stuck; return ss
  target
    | .name x => pure (.name x)
    | e => do
      -- The object and the key, which are evaluated before the value.
      unless (← get) == .waiting do return e
      (visit m).inExpr e

/-- Parts that may not be evaluated. -/
partial def maybeRun (m : Move) (es : List Expr) : Put (List Expr) := do
  unless (← get) == .waiting do return es
  let isThere := es.any fun e => occurs m.x e > 0
  if isThere && m.mustRun then set Progress.stuck; return es
  let mut out := []
  for e in es do
    if (← get) == .waiting then out := out ++ [← expr m e] else out := out ++ [e]
  if isThere && (← get) == .waiting then set Progress.stuck
  return out

partial def expr (m : Move) (e : Expr) : Put Expr := do
  unless (← get) == .waiting do return e
  match e with
  | .name x =>
    if x == m.x then set Progress.done; return m.by_
    pass m { reads := [x] }
    return e
  | .func f =>
    if occurs m.x (.func f) == 0 then return e
    if m.isTimeless then
      set Progress.done
      return subst (fun x => if x == m.x then some m.by_ else none) e
    set Progress.stuck
    return e
  | .class_ _ =>
    if occurs m.x e == 0 then pass m (effectOf e) else set Progress.stuck
    return e
  | .object _ =>
    if occurs m.x e == 0 then pass m (effectOf e); return e
    (visit m).inExpr e
  | .binary op a b =>
    if op == .and || op == .or || op == .coalesce then
      let a ← expr m a
      match ← maybeRun m [b] with
      | [b] => return .binary op a b
      | _ => return e
    else return .binary op (← expr m a) (← expr m b)
  | .cond c a b =>
    let c ← expr m c
    match ← maybeRun m [a, b] with
    | [a, b] => return .cond c a b
    | _ => return e
  | .chain _ | .tagged .. | .yieldAll _ =>
    if occurs m.x e == 0 then pass m (effectOf e) else set Progress.stuck
    return e
  | .assign op t v =>
    match op, t with
    | some _, .target (.name x) => pass m { reads := [x] }
    | none, .object .. | none, .array .. =>
      let v ← expr m v
      pass m (effectOf (.assign op t .null))
      return .assign op t v
    | _, _ => pure ()
    let t ← (visit m).pattern t
    let v ← expr m v
    match t with
    | .target (.name x) => pass m { writes := [x] }
    | _ => pass m { writesMemory := true, readsMemory := op.isSome }
    return .assign op t v
  | .update _ _ (.name x) => pass m { reads := [x], writes := [x] }; return e
  | e =>
    let e ← (visit m).inExpr e
    match e with
    | .call .. | .new .. | .yield _ | .await _ => pass m { calls := true }
    | .member .. => pass m { readsMemory := true }
    | .update .. | .unary .delete _ => pass m { readsMemory := true, writesMemory := true }
    | _ => pure ()
    return e

end

/-- Expressions that are evaluated one after the other, with the move made in one of them, and the number of that one. -/
def intoAt (m : Move) (es : List Expr) : Option (List Expr × Nat) := go 0 [] es
where
  go (i : Nat) (before : List Expr) : List Expr → Option (List Expr × Nat)
    | [] => none
    | e :: es =>
      let (e, p) := (expr m e).run .waiting
      match p with
      | .done => some (before.reverse ++ e :: es, i)
      | .stuck => none
      | .waiting => go (i + 1) (e :: before) es

def into (m : Move) (es : List Expr) : Option (List Expr) := (m.intoAt es).map (·.1)

end Move

/-! ## What a function has of its own -/

mutual
/-- Whether a function uses what an arrow function doesn't have of its own. -/
partial def ownVisit (_ : Unit) : Visit (StateM Bool) where
  expr e := do ownExpr e; return e
  stmt s := do ownStmt s; return s
  stmts ss := do ss.forM ownStmt; return ss
  target e := do ownExpr e; return e
partial def ownExpr (e : Expr) : StateM Bool Unit := do
  match e with
  | .this | .newTarget | .super | .name "arguments" => set true
  | .func f => if f.arrow then discard ((ownVisit ()).func f)
  | .class_ c =>
    c.extends_.forM ownExpr
  | .object ps =>
    for p in ps do
      match p with
      | .value k e => discard ((ownVisit ()).key k); ownExpr e
      | .method k _ _ => discard ((ownVisit ()).key k)
      | .spread e => ownExpr e
  | e => discard ((ownVisit ()).inExpr e)
partial def ownStmt (s : Stmt) : StateM Bool Unit := do
  match s with
  | .func _ | .class_ _ => pure ()
  | s => discard ((ownVisit ()).inStmt s)
end

def usesOwn (f : Func) : Bool := (((ownVisit ()).func f).run false).2

end Minify.Search
