import Minify.Search.Usage

/-!
# A script in its simplest form

Rewrites that make a script shorter, or nearer to others that do (spec 040 FR2 T5): each function with one list of its variables, sequences instead of statements, `&&`
and `?:` instead of `if`, arrow functions, functions and variables that are used once in the place of their use, and nothing that isn't used. `simplify` does them until
nothing changes.

They expect names of their own for all variables (`resolve`), and give a script in which that is still so. Some need more than the text of a script says. These are
`Liberties`, which can be taken away when the check says no. Nothing here is trusted.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

/-- What the rewrites take for granted. -/
structure Liberties where
  /-- Nobody looks at what a function without `return` gives. -/
  results : Bool := true
  /-- Nobody calls `new` on a function without `this`, or asks for its `prototype`. -/
  arrows : Bool := true
  /-- No function gets more arguments than it has parameters, and nobody asks how many it has. -/
  parameters : Bool := true
  /-- `x+=1` and `===` are about Numbers, and the same for what is compared. -/
  types : Bool := true
  /-- A function that is called in one place can have its variables there. In a loop these keep what they had in the round before. -/
  rounds : Bool := true
  /-- Nobody counts after how many jobs a promise has its value. -/
  jobs : Bool := true
  /-- Nobody looks at the variables of the script as properties of the global object, or deletes one. So an assignment makes them as well as a declaration does. -/
  loose : Bool := false
  /-- The script itself may run a loop that is in a function. That is shorter, and its own variables take more work than those of a function. -/
  loops : Bool := true
deriving BEq, Hashable, Repr, Inhabited

/-- What kind of value an expression has, when that is known. -/
inductive Kind where
  | num | str | bool | other
deriving BEq, Inhabited

structure Ctx where
  usage : Usage
  lib : Liberties
  kinds : Std.HashMap String Kind := {}
  /-- Functions that are only called, never looked at, each with the most arguments that it gets. -/
  called : Std.HashMap String Nat := {}
  /-- Those of them whose results nobody uses. -/
  silent : NameSet := {}
  /-- What is looked at is not in a function. -/
  isScript : Bool := true

/-! ## Small things -/

def zero : Expr := .num 0
def one : Expr := .num 1

/-- The expressions that one is a sequence of. -/
partial def partsOf : Expr → List Expr
  | .seq (a :: b :: es) => (a :: b :: es).flatMap partsOf
  | e => [e]

def seqOf : List Expr → Expr
  | [] => .undefined
  | [e] => e
  | es => .seq es

/-- All but the last, and the last. -/
def splitLast : List Expr → List Expr × Expr
  | [] => ([], .undefined)
  | [e] => ([], e)
  | e :: es => let (a, b) := splitLast es; (e :: a, b)

def isUndefined : Expr → Bool
  | .unary .void (.num _) => true
  | _ => false

def negative (x : Float) : Expr := if x < 0 || (x == 0 && 1.0 / x < 0) then .unary .minus (.num (-x)) else .num x

/-- A Number that is known. -/
def number? : Expr → Option Float
  | .num x => some x
  | .unary .minus (.num x) => some (-x)
  | _ => none

/-- Whether a value that is known counts as true. -/
def truth? : Expr → Option Bool
  | .bool b => some b
  | .null => some false
  | .num x => some (x != 0)
  | .unary .minus (.num x) => some (x != 0)
  | .str s => some !s.isEmpty
  | .func _ | .array [] | .object [] | .regex _ => some true
  | .unary .void (.num _) => some false
  | .unary .not e => (truth? e).map not
  | _ => none

partial def kindOf (kinds : Std.HashMap String Kind) : Expr → Kind
  | .num _ => .num
  | .str _ | .template .. => .str
  | .bool _ => .bool
  | .name x => kinds.getD x .other
  | .unary op _ => match op with
    | .not | .delete => .bool
    | .typeof => .str
    | .void => .other
    | _ => .num
  | .update .. => .num
  | .binary op a b => match op with
    | .add => match kindOf kinds a, kindOf kinds b with
      | .num, .num => .num
      | .str, _ | _, .str => .str
      | _, _ => .other
    | .lt | .gt | .le | .ge | .eq | .ne | .same | .notSame | .instanceOf | .isIn => .bool
    | .and | .or | .coalesce => both a b
    | _ => .num
  | .assign none _ e => kindOf kinds e
  | .assign (some .add) (.target t) e => kindOf kinds (.binary .add t e)
  | .assign (some op) _ _ => if [.and, .or, .coalesce, .add].contains op then .other else .num
  | .cond _ a b => both a b
  | .seq es => match es.getLast? with
    | some e => kindOf kinds e
    | none => .other
  | .member _ false (.name "length") => .num
  | .call (.member (.name "Math") _ _) .. => .num
  | .call (.member _ _ (.name f)) .. => if ["toFixed", "join", "toString", "toUpperCase", "toLowerCase", "trim", "repeat", "padStart", "padEnd", "charAt"].contains f then .str else .other
  | .call (.name "String") .. => .str
  | .call (.name "Number") .. => .num
  | _ => .other
where
  both (a b : Expr) : Kind :=
    let k := kindOf kinds a
    if k == kindOf kinds b then k else .other

/-! ## Questions about functions -/

/-- Whether a function can be an arrow function. -/
def canBeArrow (f : Func) : Bool := !f.arrow && !f.generator && f.name.isNone && !f.body.any (· matches .directive _) && !usesOwn f

mutual
/-- How functions with names are called: a State with the calls, and how often their results are used. -/
partial def callVisit (_ : Unit) : Visit (StateM (Std.HashMap String Nat × Std.HashMap String Nat × NameSet)) where
  expr e := do callExpr e; return e
  stmt s := do callStmt s; return s
  stmts ss := do ss.forM callStmt; return ss
  target e := do callExpr e; return e
partial def callExpr (e : Expr) (isVoid : Bool := false) : StateM (Std.HashMap String Nat × Std.HashMap String Nat × NameSet) Unit := do
  match e with
  | .call (.name f) _ as =>
    let n := if as.any (· matches .spread _) then 1000 else as.length
    modify fun (calls, most, used) => (calls.insert f (calls.getD f 0 + 1), most.insert f (max n (most.getD f 0)), if isVoid then used else used.insert f)
    discard ((callVisit ()).inExpr (.array as))
  | .seq es =>
    let (init, last) := splitLast es
    for e in init do callExpr e true
    callExpr last isVoid
  | .cond c a b => callExpr c; callExpr a isVoid; callExpr b isVoid
  | .binary op a b => callExpr a; callExpr b (isVoid && (op == .and || op == .or || op == .coalesce))
  | e => discard ((callVisit ()).inExpr e)
partial def callStmt (s : Stmt) : StateM (Std.HashMap String Nat × Std.HashMap String Nat × NameSet) Unit := do
  match s with
  | .expr e => callExpr e true
  | .for_ start test step body =>
    start.forM callStmt
    test.forM callExpr
    step.forM fun e => callExpr e true
    callStmt body
  | s => discard ((callVisit ()).inStmt s)
end

/-! ## What is known of a script -/

/-- The values that variables get, where these are known. -/
abbrev Values := Array (String × Option Expr)

def gets (x : String) (v : Option Expr) : StateM Values Unit := modify (·.push (x, v))

mutual
/-- All values that variables get. -/
partial def valueVisit (_ : Unit) : Visit (StateM Values) where
  expr e := do valueExpr e; return e
  stmt s := do valueStmt s; return s
  stmts ss := do ss.forM valueStmt; return ss
  target e := do valueExpr e; return e
partial def valueExpr (e : Expr) : StateM Values Unit := do
  match e with
  | .assign none (.target (.name x)) v => gets x (some v); valueExpr v
  | .assign (some _) (.target (.name x)) v => gets x (some e); valueExpr v
  | .assign _ p v => unknown (patternNames p); discard ((valueVisit ()).pattern p); valueExpr v
  | .func f =>
    unknown (slotNames (f.params.take (f.params.length - localsOf f)) ++ (f.rest.map patternNames).getD [] ++ f.name.toList)
    discard ((valueVisit ()).func f)
  | .class_ c =>
    unknown c.name.toList
    for m in c.elements do
      if let .method _ _ _ f := m then unknown (slotNames f.params ++ (f.rest.map patternNames).getD [])
    discard ((valueVisit ()).class_ c)
  | .object ps =>
    for p in ps do
      if let .method _ _ f := p then unknown (slotNames f.params ++ (f.rest.map patternNames).getD [])
    discard ((valueVisit ()).inExpr e)
  | e => discard ((valueVisit ()).inExpr e)
where
  unknown (xs : List String) : StateM Values Unit := xs.forM fun x => gets x none
partial def valueStmt (s : Stmt) : StateM Values Unit := do
  match s with
  | .decl _ ds =>
    for d in ds do
      match d with
      | .slot (.target (.name x)) (some e) => gets x (some e)
      | .slot (.target (.name _)) none => pure ()
      | d => (slotNames [d]).forM fun x => gets x none
    discard ((valueVisit ()).inStmt s)
  | .func f => valueExpr (.func f)
  | .class_ c => valueExpr (.class_ c)
  | .forIn start _ _ | .forOf _ start _ _ =>
    (match start with | .decl _ p _ | .assign p => patternNames p).forM fun x => gets x none
    discard ((valueVisit ()).inStmt s)
  | .try_ _ h _ =>
    (((h.bind (·.param)).map patternNames).getD []).forM fun x => gets x none
    discard ((valueVisit ()).inStmt s)
  | s => discard ((valueVisit ()).inStmt s)
end

/-- The kinds of the variables that only get values of one kind. -/
def kindsOf (values : Array (String × Option Expr)) : Std.HashMap String Kind := Id.run do
  let mut kinds : Std.HashMap String Kind := {}
  -- First each has the kind of a value that says it without the others, and then those that don't fit go.
  for _ in [0:4] do
    for (x, v) in values do
      if !kinds.contains x then
        if let some v := v then
          let k := kindOf kinds v
          if k != .other then kinds := kinds.insert x k
  for _ in [0:6] do
    for (x, v) in values do
      if let some k := kinds[x]? then
        unless (v.map (kindOf kinds)) == some k do kinds := kinds.insert x .other
  return kinds

def Ctx.of (ss : Script) (lib : Liberties) : Ctx :=
  let usage := Usage.ofScript ss
  let values := ((ss.forM valueStmt).run #[]).2
  let (calls, most, used) := ((ss.forM callStmt).run ({}, {}, {})).2
  let called := most.filter fun f _ => usage.isConst f && calls.getD f 0 == usage.readsOf f
  { usage, lib, kinds := kindsOf values, called, silent := .ofList (called.keys.filter fun f => !used.contains f) }

/-! ## One list of variables for each function -/

/-- The variables of a function, which are declared at its start without a value. -/
def variablesOf : List Stmt → List String × List Stmt
  | .decl .var ds :: ss => if ds.all fun | .slot (.target (.name _)) none => true | _ => false then (slotNames ds, ss) else ([], .decl .var ds :: ss)
  | ss => ([], ss)

def declaring (xs : List String) (ss : List Stmt) : List Stmt :=
  if xs.isEmpty then ss else .decl .var (xs.map fun x => .slot (.target (.name x)) none) :: ss

namespace Hoist

structure State where
  vars : Array String := #[]

abbrev H := StateM State

def add (xs : List String) : H Unit := modify fun s => { s with vars := xs.foldl (fun a x => if a.contains x then a else a.push x) s.vars }

/-- Names that stand in functions inside of these statements. -/
def innerNames (ss : List Stmt) : NameSet := (Usage.ofScript ss).captured

mutual
partial def visit (arrows inLoop : Bool) : Visit H where
  expr := expr arrows
  stmt s := do
    match ← stmt arrows inLoop s with
    | [s] => return s
    | ss => return .block ss
  stmts ss := list arrows inLoop ss
  target
    | .name x => pure (.name x)
    | e => (visit arrows inLoop).inExpr e

partial def func (arrows : Bool) (f : Func) : Func := Id.run do
  let inner : H (List Slot × Option Pattern × List Stmt) := do
    return (← (visit arrows false).slots f.params, ← (visit arrows false).patternMaybe f.rest, ← list arrows false f.body)
  let ((params, rest, body), s) := inner.run {}
  let bound := slotNames params ++ (rest.map patternNames).getD []
  let (directives, body) := (body.takeWhile (· matches .directive _), body.dropWhile (· matches .directive _))
  let f := { f with params, rest, body := directives ++ declaring (s.vars.toList.filter fun x => !bound.contains x) body }
  return if arrows && canBeArrow f then { f with arrow := true } else f

partial def expr (arrows : Bool) (e : Expr) : H Expr := do
  match e with
  | .func f => return .func (func arrows f)
  | .class_ c => .class_ <$> class_ arrows c
  | .object ps => .object <$> ps.mapM fun
    | .method k kind f => do return .method (← (visit arrows false).key k) kind (method arrows f)
    | p => (visit arrows false).property p
  | e => (visit arrows false).inExpr e

/-- A method stays one. -/
partial def method (arrows : Bool) (f : Func) : Func := { func false f with body := (func arrows { f with generator := true }).body }

partial def class_ (arrows : Bool) (c : Class) : H Class := do
  return { c with
    extends_ := ← c.extends_.mapM (expr arrows)
    elements := ← c.elements.mapM fun
      | .method s k kind f => do return .method s (← (visit arrows false).key k) kind (method arrows f)
      | .field s k init => do
        -- A field is evaluated in a function of its own.
        return .field s (← (visit arrows false).key k) (init.map fun e => ((expr arrows e).run {}).1)
      | .block ss => do
        let (ss, s) := (list arrows false ss).run {}
        return .block (declaring s.vars.toList ss) }

/-- Statements without declarations of variables. Functions come first, as they are there from the start. -/
partial def list (arrows inLoop : Bool) (ss : List Stmt) : H (List Stmt) := do
  let isFunction (s : Stmt) : Bool := s matches .func _
  let first := ss.takeWhile (· matches .directive _)
  let rest := ss.drop first.length
  return first ++ (← (rest.filter isFunction ++ rest.filter (!isFunction ·)).mapM (stmt arrows inLoop)).flatten

partial def stmt (arrows inLoop : Bool) (s : Stmt) : H (List Stmt) := do
  let v := visit arrows inLoop
  let inside := visit arrows true
  match s with
  | .func f =>
    let g := func arrows { f with name := none }
    match f.name with
    | some x => if g.arrow then add [x]; return [.expr (.assign none (.target (.name x)) (.func g))] else return [.func { g with name := some x }]
    | none => return [.func g]
  | .class_ c => return [.class_ (← class_ arrows c)]
  | .decl kind ds =>
    let isShared := kind == .var || !inLoop || (slotNames ds).all fun x => !(innerNames [s]).contains x
    let ds ← v.slots ds
    unless isShared do return [.decl kind ds]
    add (slotNames ds)
    return ds.filterMap fun
      | .slot p (some e) => some (.expr (.assign none p e))
      | .slot p none => if kind == .var || !inLoop then none else some (.expr (.assign none p .undefined))
      | .hole => none
  | .for_ start test step body =>
    let names := match start with
      | some (.decl .let_ ds) | some (.decl .const ds) => slotNames ds
      | _ => []
    let isShared := names.isEmpty || (let inner := innerNames [s]; names.all fun x => !inner.contains x)
    let start ← match start with
      | some (.decl kind ds) =>
        let ds ← v.slots ds
        if isShared then
          add (slotNames ds)
          let es := ds.filterMap fun | .slot p (some e) => some (Expr.assign none p e) | _ => none
          pure (if es.isEmpty then none else some (Stmt.expr (seqOf es)))
        else pure (some (.decl kind ds))
      | some (.expr e) => some <$> (.expr <$> expr arrows e)
      | s => pure s
    return [.for_ start (← test.mapM (expr arrows)) (← step.mapM (expr arrows)) (← inside.stmt body)]
  | .forIn start e body => return [.forIn (← forStart arrows s start) (← expr arrows e) (← inside.stmt body)]
  | .forOf a start e body => return [.forOf a (← forStart arrows s start) (← expr arrows e) (← inside.stmt body)]
  | .while_ c body => return [.while_ (← expr arrows c) (← inside.stmt body)]
  | .doWhile body c => return [.doWhile (← inside.stmt body) (← expr arrows c)]
  | .block ss =>
    let ss ← list arrows inLoop ss
    return if ss.any (fun | .decl .. | .class_ _ | .func _ => true | _ => false) then [.block ss] else ss
  | .empty => return []
  | .exportDecl _ | .exportDefault _ => return [s]
  | s => return [← v.inStmt s]

partial def forStart (arrows : Bool) (s : Stmt) (start : ForStart) : H ForStart := do
  match start with
  | .decl kind p init =>
    let p ← (visit arrows false).pattern p
    let names := patternNames p
    if kind == .var || (let inner := innerNames [s]; names.all fun x => !inner.contains x) then
      add names
      return .assign p
    return .decl kind p init
  | .assign p => .assign <$> (visit arrows false).pattern p
end

/-- A script in which each function starts with one list of its variables, without values, and functions that can be are arrow functions. -/
def script (arrows : Bool) (ss : Script) : Script :=
  let (ss, s) := (list arrows false ss).run {}
  let directives := ss.takeWhile (· matches .directive _)
  directives ++ declaring s.vars.toList (ss.drop directives.length)

end Hoist

/-! ## Expressions -/

/-- Variables that come to a function while it is rewritten. -/
abbrev S := StateM (List String)

/-- What is left of an expression when nobody needs its value. -/
partial def voided (c : Ctx) (e : Expr) : List Expr :=
  match e with
  | .this | .null | .bool _ | .num _ | .big _ | .str _ | .regex _ | .func _ | .newTarget | .importMeta => []
  | .name x => if c.usage.writesOf x + c.usage.updatesOf x > 0 || x == "undefined" then [] else [e]
  | .template _ es => es.flatMap (voided c)
  | .array is => if is.any (· matches .spread _) then [e] else is.flatMap fun | .expr e => voided c e | _ => []
  | .object ps =>
    if ps.any (fun | .spread _ | .method .. => true | .value k _ => k matches .computed _) then (if (effectOf e).isPure then [] else [e])
    else ps.flatMap fun | .value _ e => voided c e | _ => []
  | .unary .delete _ => [e]
  | .unary _ a => voided c a
  | .binary .and (.unary .not a) b => voided c (.binary .or a b)
  | .binary .or (.unary .not a) b => voided c (.binary .and a b)
  | .binary op a b =>
    if op == .and || op == .or || op == .coalesce then
      match voided c b with
      | [] => voided c a
      | es => [.binary op a (seqOf es)]
    else voided c a ++ voided c b
  | .cond t a b =>
    match voided c a, voided c b with
    | [], [] => voided c t
    | as, [] => voided c (.binary .and t (seqOf as))
    | [], bs => voided c (.binary .or t (seqOf bs))
    | as, bs => [.cond t (seqOf as) (seqOf bs)]
  | .seq es => es.flatMap (voided c)
  | .assign op (.target (.name x)) v =>
    if c.usage.readsOf x == 0 && c.usage.writesOf x > 0 then voided c v
    else match op with
      | none => if v == .name x then [] else [e]
      | _ => [e]
  | .update _ _ (.name x) => if c.usage.readsOf x == 0 && c.usage.writesOf x > 0 then [] else [e]
  | .update false up t => [.update true up t]
  | .class_ _ => if (effectOf e).isPure then [] else [e]
  | e => [e]

/-- An expression of which only is asked whether it counts as true. -/
partial def asCondition (e : Expr) : Expr :=
  match e with
  | .unary .not (.unary .not a) => asCondition a
  | .unary .not a => .unary .not (asCondition a)
  | .binary .and a b => .binary .and (asCondition a) (asCondition b)
  | .binary .or a b => .binary .or (asCondition a) (asCondition b)
  | .cond c a b => match truth? a, truth? b with
    | some true, some false => asCondition c
    | some false, some true => .unary .not (asCondition c)
    | _, _ => .cond c (asCondition a) (asCondition b)
  | .seq es => let (init, last) := splitLast es; seqOf (init ++ [asCondition last])
  | e => e

/-- The result of an operation on known Numbers, if it is no longer than the operation. -/
def folded (op : BinaryOp) (x y : Float) : Option Expr := do
  let int (f : UInt32 → UInt32 → UInt32) : Float := (f (toU x) (toU y)).toInt32.toInt.toNat.toFloat * sign (f (toU x) (toU y))
  let r ← match op with
    | .add => some (x + y)
    | .sub => some (x - y)
    | .mul => some (x * y)
    | .div => some (x / y)
    | .exp => if y == y.floor && 0 ≤ y && y ≤ 1023 && x == 2 then some (Float.pow x y) else none
    | .bitAnd => some (int (· &&& ·))
    | .bitOr => some (int (· ||| ·))
    | .bitXor => some (int (· ^^^ ·))
    | _ => none
  guard r.isFinite
  let e := negative r
  let before := (Facts.Syntax.print [.expr (.binary op (negative x) (negative y))]).length
  guard ((Facts.Syntax.print [.expr e]).length ≤ before)
  return e
where
  toU (x : Float) : UInt32 := (x.toInt64.toInt % 4294967296).toNat.toUInt32
  sign (u : UInt32) : Float := if u.toInt32.toInt < 0 then -1 else 1

/-- The absolute value, as `folded` needs it. -/
def sameEffects (c : Ctx) (a b : Expr) : Bool := commute c.usage (effectOf a) (effectOf b)

/-- Pulls what comes first in a sequence out of an expression that evaluates it first. -/
def pulled (e : Expr) (make : Expr → Expr) : Option Expr :=
  match partsOf e with
  | [_] => none
  | es => let (init, last) := splitLast es; some (seqOf (init ++ [make last]))

/-- `a + b + c` as a list. -/
partial def sumOf : Expr → List Expr
  | .binary .add a b => sumOf a ++ [b]
  | e => [e]

/-- One step for an expression whose parts are done. -/
partial def rule (c : Ctx) (e : Expr) : Option Expr :=
  match e with
  | .name "undefined" => if c.usage.writesOf "undefined" == 0 then some .undefined else none
  | .seq [_] => none
  | .seq es =>
    let (init, last) := splitLast (es.flatMap partsOf)
    let init := init.flatMap (voided c)
    -- `a=1,a` is `a=1`.
    let es := match init.reverse, last with
      | .assign op (.target (.name x)) v :: before, .name y => if x == y then before.reverse ++ [.assign op (.target (.name x)) v] else init ++ [last]
      | .update _ up (.name x) :: before, .name y => if x == y then before.reverse ++ [.update true up (.name x)] else init ++ [last]
      | _, _ => init ++ [last]
    if seqOf es == e then none else some (seqOf es)
  | .unary .not a =>
    match a with
    | .bool b => some (.bool !b)
    | .num x => some (.bool (x == 0))
    | .binary .eq x y => some (.binary .ne x y)
    | .binary .ne x y => some (.binary .eq x y)
    | .binary .same x y => some (.binary .notSame x y)
    | .binary .notSame x y => some (.binary .same x y)
    | .binary .lt x y => if areNumbers x y then some (.binary .ge x y) else pulled a (.unary .not)
    | .binary .gt x y => if areNumbers x y then some (.binary .le x y) else none
    | .binary .le x y => if areNumbers x y then some (.binary .gt x y) else none
    | .binary .ge x y => if areNumbers x y then some (.binary .lt x y) else none
    | _ => pulled a (.unary .not) <|> (let b := asCondition a; if b == a then none else some (.unary .not b))
  | .unary .void a => if isUndefined e then none else match voided c a with
    | [] => some .undefined
    | _ => none
  | .unary .typeof _ => none
  | .unary .plus (.num x) => some (.num x)
  | .unary op a => if op == .delete then none else pulled a (.unary op)
  | .binary op a b =>
    pulled a (fun a => .binary op a b) <|>
    match op with
    | .and => match truth? a with
      | some true => some b
      | some false => some a
      | none => nested .and a b
    | .or => match truth? a with
      | some true => some a
      | some false => some b
      | none => nested .or a b
    | .coalesce => match a with
      | .null => some b
      | _ => if isUndefined a then some b else none
    | .same => if sameKind a b then some (.binary .eq a b) else none
    | .notSame => if sameKind a b then some (.binary .ne a b) else none
    | .add =>
      match a, b with
      | .str x, .str y => some (.str (x ++ y))
      | .str x, .num y => some (.str (x ++ Source.ofString (numberName y)))
      | .num x, .str y => some (.str (Source.ofString (numberName x) ++ y))
      | .binary .add a (.str x), .str y => some (.binary .add a (.str (x ++ y)))
      | .binary .add a (.str x), .num y => some (.binary .add a (.str (x ++ Source.ofString (numberName y))))
      | _, _ => numbers op a b
    | _ => numbers op a b
  | .cond t a b =>
    let t' := asCondition t
    pulled t (fun t => .cond t a b) <|>
    (if t' != t then some (.cond t' a b) else none) <|>
    match truth? t with
    | some true => some a
    | some false => some b
    | none => match t with
      | .unary .not t => some (.cond t b a)
      | _ =>
        if a == b then some (seqOf (voided c t ++ [a]))
        else match a, b with
        | .bool true, .bool false => if kindOf c.kinds t == .bool then some t else some (.unary .not (.unary .not t))
        | .bool false, .bool true => some (.unary .not t)
        | .cond u x y, _ => if y == b then some (.cond (.binary .and t u) x b) else if x == b then some (.cond (.binary .and t (.unary .not u)) y b) else common t a b
        | _, .cond u x y => if a == x then some (.cond (.binary .or t u) a y) else common t a b
        | _, _ =>
          if a == t && (t matches .name _) then some (.binary .or t b)
          else if b == t && (t matches .name _) then some (.binary .and t a)
          else common t a b
  | .assign none (.target t) v =>
    (match t with
      -- Maybe nobody reads the variable.
      | .name x => if c.usage.readsOf x + c.usage.updatesOf x == 0 && c.usage.writesOf x > 0 then some v else pulled v (fun v => .assign none (.target t) v)
      | .member (.name x) false (.name _) => if c.usage.isConst x then pulled v (fun v => .assign none (.target t) v) else none
      | _ => none) <|>
    match v with
    | .binary op a b =>
      if [.add, .sub, .mul, .div, .rem, .exp, .shl, .sar, .shr, .bitAnd, .bitOr, .bitXor].contains op && (effectOf t).isPure then
        if a == t then some (.assign (some op) (.target t) b)
        else if b == t && (effectOf a).isPure && ([.mul, .bitAnd, .bitOr, .bitXor].contains op || (op == .add && kindOf c.kinds e == .num)) then some (.assign (some op) (.target t) a)
        else none
      else none
    | _ => none
  | .assign (some op) (.target t) (.num x) =>
    if x == 1 && (op == .sub || (op == .add && (c.lib.types || kindOf c.kinds t == .num))) then some (.update true (op == .add) t) else none
  | .member o opt (.computed (.str s)) =>
    let x := Source.toText s
    if isIdentifier x then some (.member o opt (.name x)) else none
  | .member o false k => taken o k <|> pulled o (fun o => .member o false k)
  | .call (.member (.name "String") ..) .. => none
  | .call f false as =>
    -- What comes before the function in a sequence, but not where that takes its *this* away.
    (match f with
      | .member o false k =>
        -- A function of a list that is made here doesn't get the list as *this* any more, so it must not ask.
        (match taken o k with
          | some (.func g) => if g.arrow || !usesOwn g then some (.call (.func g) false as) else none
          | _ => none) <|> pulled o (fun o => .call (.member o false k) false as)
      | .seq es => match splitLast es with
        | (init, .name x) => if x == "eval" then none else some (seqOf (init ++ [.call (.name x) false as]))
        | (init, .func g) => some (seqOf (init ++ [.call (.func g) false as]))
        | _ => none
      | _ => none) <|>
    (match as with
      | .expr a :: as => if (match f with | .name x => c.usage.isConst x | .func _ => true | _ => false) then pulled a (fun a => .call f false (.expr a :: as)) else none
      | _ => none) <|>
    (match as.getLast? with
      | some (.expr a) => if isUndefined a then some (.call f false as.dropLast) else none
      | _ => none)
  | .new (.name x) [] => if c.usage.writesOf x > 0 then none else if x == "Array" then some (.array []) else if x == "Object" then some (.object []) else none
  | .new (.name x) as => if c.usage.writesOf x == 0 && ["Error", "TypeError", "RangeError", "SyntaxError", "Array", "Function", "RegExp"].contains x then some (.call (.name x) false as) else none
  | .template [t] [] => some (.str t)
  | .template ts es => match es.findIdx? (· matches .str _) with
    | some i => match es[i]?, ts[i]?, ts[i + 1]? with
      | some (.str s), some t, some u => some (.template (ts.take i ++ [t ++ s ++ u] ++ ts.drop (i + 2)) (es.eraseIdx i))
      | _, _, _ => none
    | none => none
  | .func f => if c.lib.arrows && canBeArrow f then some (.func { f with arrow := true }) else none
  | .object ps =>
    -- The properties of an object that is copied at once.
    let flat := ps.flatMap fun
      | .spread (.object qs) => if qs.any (· matches .method _ .get _ | .method _ .set _) then [.spread (.object qs)] else qs
      | .spread (.cond t a (.object [.spread b])) => [.spread (.cond t a b)]
      | .spread (.num _) => []
      | p => [p]
    if flat == ps then none else some (.object flat)
  | _ => none
where
  /-- One element of a list, or one property of an object, that is made here and has nothing else that counts. -/
  taken (o : Expr) (k : Key) : Option Expr := match o, k with
    | .array is, .computed (.num n) => do
      let es ← is.mapM fun | .expr e => some e | _ => none
      let i := n.toUInt64.toNat
      guard (i.toFloat == n && es.zipIdx.all fun (e, j) => i == j || (effectOf e).isPure)
      es[i]?
    | .object ps, .name x => do
      let vs ← ps.mapM fun | .value (.name y) e => some (y, e) | _ => none
      guard (vs.all (fun (y, e) => y == x || (effectOf e).isPure) && vs.countP (·.1 == x) == 1 && !vs.any (·.1 == "__proto__"))
      (vs.find? (·.1 == x)).map (·.2)
    | _, _ => none
  areNumbers (x y : Expr) : Bool := kindOf c.kinds x == .num && kindOf c.kinds y == .num
  sameKind (x y : Expr) : Bool :=
    let k := kindOf c.kinds x
    let l := kindOf c.kinds y
    (k != .other && k == l) || (c.lib.types && ((k != .other && k != .bool) || (l != .other && l != .bool)))
  /-- `a&&(b&&c)` is `(a&&b)&&c`. -/
  nested (op : BinaryOp) (a b : Expr) : Option Expr := match b with
    | .binary op' x y => if op' == op then some (.binary op (.binary op a x) y) else none
    | _ => none
  numbers (op : BinaryOp) (a b : Expr) : Option Expr := do folded op (← number? a) (← number? b)
  /-- What both sides of a `?:` have in common is said once. -/
  common (t a b : Expr) : Option Expr :=
    match a, b with
    | .assign op p x, .assign op' q y =>
      if op == op' && p == q && (match p with | .target (.name _) => true | .target p => (effectOf p).isPure && sameEffects c p t | _ => false) then some (.assign op p (.cond t x y)) else none
    | .call f false as, .call g false bs =>
      if f == g && as.length == bs.length && (effectOf f).isPure && sameEffects c f t then
        match (as.zip bs).filter fun (a, b) => a != b with
        | [_] => do
          let as ← (as.zip bs).mapM fun
            | (.expr a, .expr b) => some (Item.expr (if a == b then a else .cond t a b))
            | (a, b) => if a == b then some a else none
          -- Arguments that come before the other one are evaluated before the condition now.
          let first := as.takeWhile fun | .expr (.cond u ..) => u != t | _ => true
          if first.all fun | .expr a => (effectOf a).isPure && sameEffects c a t | _ => false then some (.call f false as) else none
        | _ => none
      else none
    | .seq as, _ =>
      let (ai, al) := splitLast as
      let (bi, bl) := splitLast (partsOf b)
      if al == bl then some (seqOf (voided c (.cond t (seqOf (ai ++ [.num 0])) (seqOf (bi ++ [.num 0]))) ++ [al])) else none
    | _, .seq bs =>
      let (bi, bl) := splitLast bs
      if a == bl then some (seqOf (voided c (.cond t (.num 0) (seqOf (bi ++ [.num 0]))) ++ [a])) else none
    | _, _ => none

/-- All steps for an expression whose parts are done. -/
partial def ruled (c : Ctx) (e : Expr) (fuel : Nat := 50) : Expr :=
  if fuel == 0 then e else
  match rule c e with
  | some e' => if e' == e then e else ruled c e' (fuel - 1)
  | none => e

/-! ## Statements -/

def headed (es : List Expr) : List Stmt := if es.isEmpty then [] else [.expr (seqOf es)]

/-- Expressions go into the statement behind them. -/
def joined (ss : List Stmt) : List Stmt := go [] ss
where
  go (es : List Expr) : List Stmt → List Stmt
    | [] => headed es
    | s :: ss =>
      let with_ (e : Expr) : Expr := seqOf (es ++ partsOf e)
      match s with
      | .empty => go es ss
      | .expr e => go (es ++ partsOf e) ss
      | .return_ (some e) => [.return_ (some (with_ e))]
      | .return_ none | .break_ _ | .continue_ _ => headed es ++ [s]
      | .throw e => [.throw (with_ e)]
      | .if_ c a b => .if_ (with_ c) a b :: go [] ss
      | .switch e cs => .switch (with_ e) cs :: go [] ss
      | .while_ c b => .for_ (headed es).head? (some c) none b :: go [] ss
      | .for_ none t st b => .for_ (headed es).head? t st b :: go [] ss
      | .for_ (some (.expr e)) t st b => .for_ (some (.expr (with_ e))) t st b :: go [] ss
      | .forIn start e b => .forIn start (with_ e) b :: go [] ss
      | s => headed es ++ s :: go [] ss

/-- What statements come to: expressions that are evaluated, and the value of a `return`, if they end with one. -/
structure Tail where
  es : List Expr := []
  /-- `none`: they come to their end. `some none`: `return;`. -/
  value : Option (Option Expr) := none

/-- Statements as one expression, if they can be. `exit` says what a statement that leaves gives. -/
partial def tailOf (exit : Stmt → Option (Option Expr)) : List Stmt → Option Tail
  | [] => some {}
  | s :: ss =>
    match exit s with
    | some v => match v with
      | some v => let (init, last) := splitLast (partsOf v); some ⟨init, some (some last)⟩
      | none => some ⟨[], some none⟩
    | none => match s with
      | .empty => tailOf exit ss
      | .expr e => do
        let t ← tailOf exit ss
        return { t with es := partsOf e ++ t.es }
      | .block bs => if bs.any (· matches .decl ..) then none else tailOf exit (bs ++ ss)
      | .if_ c a b => do
        let x ← tailOf exit [a]
        let y ← tailOf exit b.toList
        match x.value, y.value with
        | none, none =>
          let rest ← tailOf exit ss
          return { rest with es := condOf c x.es y.es ++ rest.es }
        | some v, none => do
          let y ← tailOf exit (b.toList ++ ss)
          both c ⟨x.es, some v⟩ y
        | none, some w => do
          let x ← tailOf exit (a :: ss)
          both c x ⟨y.es, some w⟩
        | some _, some _ => both c x y
      | _ => none
where
  condOf (c : Expr) (as bs : List Expr) : List Expr :=
    match as, bs with
    | [], [] => partsOf c
    | as, [] => [.binary .and c (seqOf as)]
    | [], bs => [.binary .or c (seqOf bs)]
    | as, bs => [.cond c (seqOf as) (seqOf bs)]
  both (c : Expr) (x y : Tail) : Option Tail :=
    match x.value.join, y.value.join with
    | none, none => some { es := condOf c x.es y.es, value := if x.value.isSome && y.value.isSome then some none else none }
    | v, w => some { es := [], value := some (some (.cond c (seqOf (x.es ++ [v.getD .undefined])) (seqOf (y.es ++ [w.getD .undefined])))) }

/-- Whether a loop body continues the loop somewhere inside. -/
partial def hasContinue : Stmt → Bool
  | .continue_ _ => true
  | .block ss => ss.any hasContinue
  | .if_ _ a b => hasContinue a || (b.map hasContinue).getD false
  | .labelled _ s | .with_ _ s => hasContinue s
  | .try_ a h f => a.any hasContinue || (h.map fun h => h.body.any hasContinue).getD false || (f.map fun f => f.any hasContinue).getD false
  | .switch _ cs => cs.any fun c => c.body.any hasContinue
  | .for_ _ _ _ s | .forIn _ _ s | .forOf _ _ _ s | .while_ _ s | .doWhile s _ => hasContinue s
  | _ => false

/-- What an expression evaluates before all else, as a list, and how it goes on without a part of it. -/
def asBlock : List Stmt → Stmt
  | [] => .empty
  | [s] => s
  | ss => .block ss

mutual
partial def shortVisit (isOwn : String → Bool) : Visit Id where
  expr := short isOwn
  stmt := shortStmt isOwn
  stmts ss := ss.map (shortStmt isOwn)
  target := short isOwn
partial def short (isOwn : String → Bool) (e : Expr) : Expr :=
  match e with
  | .name x => if isOwn x then .name "x" else e
  | .member o opt (.name k) => .member (short isOwn o) opt (.name k)
  | e => (shortVisit isOwn).inExpr e
partial def shortStmt (isOwn : String → Bool) (s : Stmt) : Stmt := (shortVisit isOwn).inStmt s
end

/-- How long an expression is when its variables have short names. -/
def measured (c : Ctx) (e : Expr) : Nat := (Facts.Syntax.print [.expr (short (fun x => c.usage.writesOf x + c.usage.updatesOf x > 0) e)]).length

/-- The expressions that a statement evaluates first, and the statement without some of them. -/
def headOf : Stmt → Option (List Expr × (List Expr → List Stmt))
  | .expr e => some (partsOf e, headed)
  | .return_ (some e) => some (partsOf e, fun es => [.return_ (some (seqOf es))])
  | .throw e => some (partsOf e, fun es => [.throw (seqOf es)])
  | .if_ t a b => some (partsOf t, fun es => [.if_ (seqOf es) a b])
  | .switch e cs => some (partsOf e, fun es => [.switch (seqOf es) cs])
  | .forIn start e b => some (partsOf e, fun es => [.forIn start (seqOf es) b])
  | .forOf a start e b => some (partsOf e, fun es => [.forOf a start (seqOf es) b])
  | .for_ (some (.expr e)) t st b => some (partsOf e, fun es => [.for_ (headed es).head? t st b])
  | _ => none

/-- Whether a statement has a `return` in it that belongs to the function around. -/
partial def hasReturn (s : Stmt) : Bool := match s with
  | .return_ _ => true
  | .block ss => ss.any hasReturn
  | .if_ _ a b => hasReturn a || (b.map hasReturn).getD false
  | .for_ _ _ _ s | .forIn _ _ s | .forOf _ _ _ s | .while_ _ s | .doWhile s _ | .labelled _ s | .with_ _ s => hasReturn s
  | .try_ b h f => b.any hasReturn || (h.map fun h => h.body.any hasReturn).getD false || (f.map fun f => f.any hasReturn).getD false
  | .switch _ cs => cs.any fun c => c.body.any hasReturn
  | _ => false

/-- Whether a statement has a `break` in it that belongs to the `switch` or the loop around. -/
partial def hasBreak (s : Stmt) : Bool := match s with
  | .break_ none => true
  | .block ss => ss.any hasBreak
  | .if_ _ a b => hasBreak a || (b.map hasBreak).getD false
  | .labelled _ s | .with_ _ s => hasBreak s
  | .try_ b h f => b.any hasBreak || (h.map fun h => h.body.any hasBreak).getD false || (f.map fun f => f.any hasBreak).getD false
  | _ => false

/-- A `switch` as conditions, when no case goes on into the next one. The value that is compared gets a name when it needs one. -/
def asConditions (e : Expr) (cs : List Case) : Option (Bool × Stmt) := do
  -- Cases without statements belong to the next one.
  let (groups, rest) := cs.foldl (fun (groups, tests) c =>
    if c.body.isEmpty then (groups, tests ++ [c.test]) else (groups ++ [(tests ++ [c.test], c.body)], [])) (([] : List (List (Option Expr) × List Stmt)), ([] : List (Option Expr)))
  let _ := rest
  let n := groups.length
  let bodies ← groups.zipIdx.mapM fun ((tests, body), i) => do
    let body ← match body.reverse with
      | .break_ none :: before => some before.reverse
      | .return_ _ :: _ | .throw _ :: _ | .continue_ _ :: _ => some body
      | _ => if i + 1 == n then some body else none
    guard (!body.any hasBreak)
    return (tests, body)
  let count := (bodies.flatMap fun (tests, _) => tests.filterMap id).length
  guard (count > 0)
  let block (ss : List Stmt) : Stmt := match ss with | [s] => s | ss => .block ss
  let (first, again, needsName) : Expr × Expr × Bool := match e with
    | .name _ => (e, e, false)
    | .assign none (.target (.name x)) _ => (e, .name x, false)
    | e => if count ≤ 1 then (e, e, false) else (.assign none (.target (.name "%switch")) e, .name "%switch", true)
  let last := (bodies.find? fun (tests, _) => tests.any (·.isNone)).map (block ·.2)
  let tested := bodies.filter fun (tests, _) => tests.all (·.isSome)
  let chain := tested.reverse.foldl (init := last) fun acc (tests, body) =>
    match tests.filterMap id with
    | [] => acc
    | t :: ts => some (.if_ (ts.foldl (fun c t => .binary .or c (.binary .same again t)) (.binary .same again t)) (block body) acc)
  -- The first test makes the value.
  let chain ← chain
  let rec set (c : Expr) : Expr := match c with
    | .binary .or a b => .binary .or (set a) b
    | .binary .same _ t => .binary .same first t
    | c => c
  match chain with
  | .if_ c a b => return (needsName, .if_ (set c) a b)
  | s => return (false, s)

/-- Values that are assigned and then read go where they are read. `wrapped`: a sequence needs parentheses here, and one expression doesn't. -/
partial def collapsed (c : Ctx) (wrapped : Bool) : List Expr → List Expr
  | [] => []
  | e :: es =>
    let es := collapsed c wrapped es
    -- `f(x),x++` is `f(x++)`.
    let es := match es with
      | .update _ up (.name x) :: rest =>
        if occurs x e == 1 then
          match (Move.of c.usage x (.update false up (.name x))).into [e] with
          | some [e'] => e' :: rest
          | _ => e :: es
        else e :: es
      | _ => e :: es
    let (e, es) := (es.headD e, es.tail)
    let u := c.usage
    match e with
    | .assign none (.target (.name x)) v =>
      if u.readsOf x == 1 && u.writesOf x == 1 && u.updatesOf x == 0 then
        ((Move.of u x v).into es).getD (move e es x e)
      else move e es x e
    | .assign (some _) (.target (.name x)) _ => move e es x e
    | .update _ up (.name x) => move e es x (.update true up (.name x))
    | _ => e :: es
where
  /-- Only when that is shorter. -/
  move (e : Expr) (es : List Expr) (x : String) (by_ : Expr) : List Expr :=
    match (Move.of c.usage x by_).intoAt es with
    | some (es', i) =>
      -- What comes behind is the same, and only counts as something more in the list.
      let more := if i + 1 < es'.length then [zero] else []
      if size (es'.take (i + 1) ++ more) < size (e :: es.take (i + 1) ++ more) then es' else e :: es
    | none => e :: es
  size (es : List Expr) : Nat := measured c (if wrapped then .array [.expr (seqOf es)] else seqOf es)

/-- Whether a statement is a loop or has one in it, outside of functions. -/
partial def hasLoop : Stmt → Bool
  | .for_ .. | .forIn .. | .forOf .. | .while_ .. | .doWhile .. => true
  | .if_ _ a b => hasLoop a || (b.map hasLoop).getD false
  | .block ss => ss.any hasLoop
  | .labelled _ s => hasLoop s
  | .try_ b h f => b.any hasLoop || (h.map fun h => h.body.any hasLoop).getD false || (f.map (·.any hasLoop)).getD false
  | .switch _ cs => cs.any (·.body.any hasLoop)
  | _ => false

/-- The parameters of a function that is called at once become variables, and its body stands for the call. -/
def unfolded (c : Ctx) (f : Func) (args : List Item) : Option (List String × List Expr × List Stmt) := do
  guard (!f.async && !f.generator && f.rest.isNone && f.name.isNone && (f.arrow || !usesOwn f))
  let (vars, body) := variablesOf f.body
  guard (c.lib.loops || !c.isScript || !body.any hasLoop)
  let args ← args.mapM fun | .expr e => some e | _ => none
  guard (!body.any (· matches .directive _))
  let n := f.params.length
  let given := args.take n
  let more := (args.drop n).flatMap (voided c)
  let sets ← ((f.params.zipIdx).filter fun (p, i) => i < n - localsOf f || i < given.length || p matches .slot _ (some _)).mapM fun (p, i) => match p, given[i]? with
    | .slot p none, some a => some (Expr.assign none p a)
    | .slot (.target (.name x)) none, none => some (.assign none (.target (.name x)) .undefined)
    | .slot p (some d), none => some (.assign none p d)
    | .slot p (some d), some a => if isUndefined a then some (.assign none p d) else if (effectOf a).isPure && truth? a == some true then some (.assign none p a) else none
    | _, _ => none
  return (slotNames f.params ++ vars, sets ++ more, body)

/-- The same for a call of an async function that is awaited: its body can stand there, since it is another async function there. -/
def awaitedCall (c : Ctx) (e : Expr) : Option (Func × List Item) := match e with
  | .await (.call (.func f) false as) => if c.lib.jobs && f.async && !f.generator then some ({ f with async := false }, as) else none
  | _ => none

/-- `await` of a value, where that can be a promise. -/
def awaited (v : Expr) : Expr := match v with
  | .null | .bool _ | .num _ | .big _ | .str _ | .template .. | .array _ | .object _ | .func _ | .unary .. | .update .. | .await _ => v
  | .binary op .. => if op == .and || op == .or || op == .coalesce then .await v else v
  | v => .await v

/-- A name for a variable that had the name of a parameter. -/
partial def declaredName (c : Ctx) (x : String) : String :=
  let y := x ++ "'"
  if c.usage.readsOf y + c.usage.writesOf y + c.usage.updatesOf y > 0 then declaredName c y else y

mutual

partial def visit (c : Ctx) : Visit S where
  expr := simp c
  stmt s := do return asBlock (← stmts c [s])
  stmts := stmts c
  target
    | .name x => pure (.name x)
    | e => (visit c).inExpr e

/-- An expression in its simplest form. -/
partial def simp (c : Ctx) (e : Expr) : S Expr := do
  match e with
  | .func f =>
    -- A name that nobody reads isn't needed.
    let f := if f.name.any fun x => c.usage.readsOf x == 0 then { f with name := none } else f
    return ruled c (.func (← func c f false none))
  | .assign none (.target (.name x)) (.func f) => return ruled c (.assign none (.target (.name x)) (ruled c (.func (← func c f (c.silent.contains x) c.called[x]?))))
  | .class_ cl => .class_ <$> class_ c cl
  | .object ps =>
    let ps ← ps.mapM fun
      | .method k kind f => do return .method (← (visit c).key k) kind (← func c f false (some 1000))
      | p => (visit c).property p
    return ruled c (.object ps)
  | .seq [e] => return .seq [← simp c e]
  | .call (.member o opt k) opt' as =>
    -- The member isn't rewritten on its own: the call gets its *this* from it.
    let o ← simp c o
    let k ← (visit c).key k
    let k := match ruled c (.member .this opt k) with | .member _ _ k => k | _ => k
    return ruled c (.call (.member o opt k) opt' (← each (visit c).item as))
  | .await e =>
    let e := Expr.await (← simp c e)
    let some (g, as) := awaitedCall c e | return e
    let some (vars, sets, body) := unfolded c g as | return e
    let some t := tailOf (fun | .return_ v => some v | _ => none) body | return e
    modify (· ++ vars)
    return ruled c (seqOf (collapsed c false (sets ++ t.es ++ [awaited ((t.value.getD none).getD .undefined)])))
  | .call (.seq es) opt as => return ruled c (.call (.seq (← es.mapM (simp c))) opt (← each (visit c).item as))
  | .call f false as =>
    let f ← simp c f
    let as ← each (visit c).item as
    match f with
    | .func g =>
      match unfolded c g as with
      | some (vars, sets, body) =>
        match tailOf (fun | .return_ v => some v | _ => none) body with
        | some t =>
          modify (· ++ vars)
          let value := (t.value.getD none).getD .undefined
          let es := sets ++ t.es ++ [value]
          return ruled c (seqOf (collapsed c false es))
        | none => return ruled c (.call f false as)
      | none => return ruled c (.call f false as)
    | _ => return ruled c (.call f false as)
  | e =>
    let e := ruled c (← (visit c).inExpr e)
    match e with
    | .seq [e] => return .seq [e]
    | .seq es => return ruled c (seqOf (collapsed c false es))
    | e => return e

/-- The inside of a function. `silent`: nobody uses what it gives. `most`: how many arguments it gets, when that is known. -/
partial def func (c : Ctx) (f : Func) (silent : Bool) (most : Option Nat) : S Func := do
  let c := { c with isScript := false }
  let outer ← get
  set ([] : List String)
  let params ← (visit c).slots f.params
  let rest ← (visit c).patternMaybe f.rest
  let directives := f.body.takeWhile (· matches .directive _)
  let (vars, body) := variablesOf (f.body.drop directives.length)
  let body ← stmts c body true
  let added ← get
  set outer
  -- Nobody sees what these give.
  let isSilent := silent || (c.lib.results && f.arrow)
  -- An arrow function with one expression needs no parentheses for it.
  let single (e : Expr) : Expr := match e with
    | .seq [e] => .seq [e]
    | e => seqOf (collapsed c true (partsOf e))
  let body := match body with
    | [.expr e] => if f.arrow && isSilent && !f.async then [.return_ (some (single e))] else body
    | [.return_ (some e)] => if f.arrow then [.return_ (some (single e))] else body
    | body => body
  let bound := slotNames params ++ (rest.map patternNames).getD []
  let present := namesIn body
  let vars := (vars ++ added).eraseDups.filter fun x => !bound.contains x && (present.contains x || occurs x (.func { f with params, rest, body := [] }) > 0)
  -- Variables can be parameters that nobody gives a value. Where a function looks at its arguments, these would change with the variable.
  let asParams := rest.isNone && !vars.isEmpty && !(f.body.any (· matches .directive _)) && most != some 1000 && !(!f.arrow && looksAtArguments f) &&
    (c.lib.parameters || most.any (· ≤ params.length))
  -- Parameters at the end that nobody needs, and variables that are parameters already.
  let isUsed (p : Slot) : Bool := match p with
    | .slot (.target (.name x)) none => present.contains x || occurs x (.func { f with params := params.filter (· != p), rest, body := [] }) > 0
    | _ => true
  let (own, locals) := params.splitAt (params.length - localsOf f)
  let locals := locals.filter isUsed
  let own := if c.lib.parameters && rest.isNone && locals.isEmpty && !asParams && most != some 1000 then (own.reverse.dropWhile fun p => !isUsed p).reverse else own
  let f := { f with params := own ++ locals, rest }
  if asParams then
    -- What was a parameter of another function is a variable now.
    let (body, vars) := vars.foldl (fun (body, vars) x =>
      if isLocal x then (body, vars ++ [x]) else let y := declaredName c x; (body.map (mergeStmt x y), vars ++ [y])) (body, [])
    return { f with params := f.params ++ vars.map (fun x => .slot (.target (.name x)) none), body := directives ++ body }
  else return { f with body := directives ++ declaring vars body }

partial def class_ (c : Ctx) (cl : Class) : S Class := do
  return { cl with
    extends_ := ← cl.extends_.mapM (simp c)
    elements := ← cl.elements.mapM fun
      | .method s k kind f => do
        -- The parameters of a getter and of a setter are counted.
        return .method s (← (visit c).key k) kind (← func c f false (if kind == .method then none else some 1000))
      | .field s k init => do return .field s (← (visit c).key k) (← init.mapM (simp c))
      | .block ss => do return .block (← stmts c ss) }

/-- Statements in their simplest form. -/
partial def stmts (c : Ctx) (ss : List Stmt) (isBody : Bool := false) : S (List Stmt) := do
  let ss := (← ss.mapM (stmt c)).flatten
  let ss := (← (joined ss).mapM spliced).flatten
  let ss := joined ss
  let ss := if isBody then tailed (fun | .return_ v => some v | _ => none) (·.map fun v => .return_ (some v)) ss else ss
  return joined (ss.flatMap fun s => heads s)
where
  /-- A function that is called where a statement starts stands there with its statements. -/
  spliced (s : Stmt) : S (List Stmt) := do
    unless c.lib.rounds do return [s]
    match headOf s with
    | none => return [s]
    | some (es, rebuild) =>
      let rec go (before : List Expr) : List Expr → S (List Stmt)
        | [] => return [s]
        | e :: rest => do
          let call := match e with
            | .call (.func f) false as => some (f, as, id)
            | .assign none (.target (.name x)) (.call (.func f) false as) => some (f, as, Expr.assign none (.target (.name x)))
            | .assign none (.target (.name x)) v => (awaitedCall c v).map fun (f, as) => (f, as, fun v => .assign none (.target (.name x)) (awaited v))
            | e => (awaitedCall c e).map fun (f, as) => (f, as, awaited)
          match call.bind fun (f, as, put) => (unfolded c f as).map fun u => (u, put) with
          | none => go (before ++ [e]) rest
          | some ((vars, sets, body), put) =>
            let (inner, value) := match body.reverse with
              | .return_ v :: before => (before.reverse, v.getD .undefined)
              | _ => (body, .undefined)
            if inner.any hasReturn then go (before ++ [e]) rest
            else
              modify (· ++ vars)
              return headed (before ++ sets) ++ inner ++ rebuild (partsOf (put value) ++ rest)
      go [] es
  /-- The longest end of the statements that is one expression. -/
  tailed (exit : Stmt → Option (Option Expr)) (leave : Option Expr → Option Stmt) : List Stmt → List Stmt
    | [] => []
    | s :: ss =>
      match tailOf exit (s :: ss) with
      | some t => match t.value with
        | some (some v) => (leave (some (ruled c (seqOf (t.es ++ [v]))))).toList
        | _ => headed (t.es.flatMap fun e => voided c (ruled c e))
      | none => s :: tailed exit leave ss
  /-- Assignments in the first expression of a statement go where they are read. -/
  heads (s : Stmt) : List Stmt :=
    let on (e : Expr) : Expr := seqOf (collapsed c false (partsOf e))
    match s with
    | .expr e => headed (collapsed c false ((partsOf e).flatMap (voided c)))
    | .return_ (some e) => [.return_ (some (on e))]
    | .throw e => [.throw (on e)]
    | .if_ t a b => [.if_ (on t) a b]
    | .switch e cs => [.switch (on e) cs]
    | .for_ (some (.expr e)) t st b => [.for_ (headed (collapsed c false ((partsOf e).flatMap (voided c)))).head? t st b]
    | .forIn start e b => [.forIn start (on e) b]
    | .forOf a start e b => [.forOf a start (on e) b]
    | s => [s]

partial def stmt (c : Ctx) (s : Stmt) : S (List Stmt) := do
  match s with
  | .expr e =>
    let e ← simp c e
    return headed ((partsOf e).flatMap (voided c))
  | .decl kind ds =>
    -- What is left of these belongs to a loop.
    return [.decl kind (← (visit c).slots ds)]
  | .func f =>
    match f.name with
    | some x => if c.usage.readsOf x == 0 then return [] else return [.func (← func c f (c.silent.contains x) c.called[x]?)]
    | none => return [.func (← func c f false none)]
  | .class_ cl =>
    match cl.name with
    | some x => if c.usage.readsOf x == 0 && (effectOf (.class_ cl)).isPure then return [] else return [.class_ (← class_ c cl)]
    | none => return [.class_ (← class_ c cl)]
  | .block ss =>
    let ss ← stmts c ss
    return if ss.any (fun | .decl .. | .class_ _ | .func _ => true | _ => false) then [.block ss] else ss
  | .if_ t a b =>
    let t := asCondition (← simp c t)
    let a ← stmts c [a]
    let b ← stmts c b.toList
    match truth? t with
    | some true => return a
    | some false => return b
    | none => pure ()
    let t := ruled c (.unary .not (.unary .not t))
    let t := asCondition t
    match a, b with
    | [], [] => return headed (voided c t)
    | [.expr x], [] => return headed (voided c (ruled c (.binary .and t x)))
    | [], [.expr y] => return headed (voided c (ruled c (.binary .or t y)))
    | [.expr x], [.expr y] => return headed (voided c (ruled c (.cond t x y)))
    | [.return_ (some x)], [.return_ (some y)] => return [.return_ (some (ruled c (.cond t x y)))]
    | [.throw x], [.throw y] => return [.throw (ruled c (.cond t x y))]
    | [], b => return [.if_ (ruled c (.unary .not t)) (asBlock b) none]
    | a, [] => return [.if_ t (asBlock a) none]
    | a, b => match t with
      | .unary .not t => return [.if_ t (asBlock b) (some (asBlock a))]
      | t => return [.if_ t (asBlock a) (some (asBlock b))]
  | .while_ t body => stmt c (.for_ none (some t) none body)
  | .for_ start test step body =>
    let start ← start.mapM fun
      | .expr e => do return Stmt.expr (← simp c e)
      | s => (visit c).inStmt s
    let start := match start with
      | some (.expr e) => (headed ((partsOf e).flatMap (voided c))).head?
      | s => s
    let test ← test.mapM fun e => return asCondition (← simp c e)
    let test := if test.any fun t => truth? t == some true then none else test
    let step ← step.mapM (simp c)
    let steps := (step.map fun e => (partsOf e).flatMap (voided c)).getD []
    let body := loopBody c (← stmts c [body])
    -- A loop that is left at the start of its body has the condition in its head.
    let (test, body) := match body with
      | .if_ t (.break_ none) none :: rest =>
        let go := asCondition (ruled c (.unary .not t))
        (some (match test with | some u => ruled c (.binary .and u go) | none => go), rest)
      | _ => (test, body)
    -- The last expression of a body with more than one statement goes into the head.
    let (body, steps) := match body.reverse with
      | .expr e :: [s] => if hasContinue s then (body, steps) else ([s], partsOf e ++ steps)
      | _ => (body, steps)
    return [.for_ start test (if steps.isEmpty then none else some (seqOf (collapsed c false steps))) (asBlock body)]
  | .doWhile body t => return [.doWhile (asBlock (← stmts c [body])) (asCondition (← simp c t))]
  | .forIn start e body => return [.forIn (← (visit c).forStart start) (← simp c e) (asBlock (loopBody c (← stmts c [body])))]
  | .forOf a start e body => return [.forOf a (← (visit c).forStart start) (← simp c e) (asBlock (loopBody c (← stmts c [body])))]
  | .return_ (some e) =>
    let e ← simp c e
    return if isUndefined e then [.return_ none] else [.return_ (some e)]
  | .empty => return []
  | .switch e cs =>
    match asConditions e cs with
    | some (needsName, s) =>
      if needsName then modify (· ++ ["%switch"])
      stmt c s
    | none => return [← (visit c).inStmt s]
  | s => return [← (visit c).inStmt s]
where
  /-- The end of a round is an exit, too. -/
  loopBody (c : Ctx) (ss : List Stmt) : List Stmt :=
    if ss.any hasContinue then
      match tailOf (fun | .continue_ none => some none | _ => none) ss with
      | some t => headed (t.es.flatMap fun e => voided c (ruled c e))
      | none => ss
    else ss

end

/-! ## Values that are known everywhere -/

mutual
/-- Assignments whose value nobody uses, to variables that get no other one. -/
partial def settingVisit (_ : Unit) : Visit (StateM (Array (String × Expr))) where
  expr e := do settingExpr false e; return e
  stmt s := do settingStmt s; return s
  stmts ss := do ss.forM settingStmt; return ss
  target e := do settingExpr false e; return e
partial def settingExpr (isVoid : Bool) (e : Expr) : StateM (Array (String × Expr)) Unit := do
  match e with
  | .assign none (.target (.name x)) v => if isVoid then modify (·.push (x, v)); settingExpr false v
  | .seq es =>
    let (init, last) := splitLast es
    init.forM (settingExpr true)
    settingExpr isVoid last
  | e => discard ((settingVisit ()).inExpr e)
partial def settingStmt (s : Stmt) : StateM (Array (String × Expr)) Unit := do
  match s with
  | .expr e => settingExpr true e
  | .for_ start test step body =>
    start.forM settingStmt
    test.forM (settingExpr false)
    step.forM (settingExpr true)
    settingStmt body
  | s => discard ((settingVisit ()).inStmt s)
end

def lengthOf (e : Expr) : Nat := (Facts.Syntax.print [.expr (.seq [e])]).length - 2

/-- Functions that are used once, and constants that are shorter than their names, in the places of their uses. -/
def inlined (c : Ctx) (ss : Script) : Script := Id.run do
  let u := c.usage
  let sets := ((ss.forM settingStmt).run #[]).2
  let mut to : Std.HashMap String Expr := {}
  let mut inside : NameSet := {}
  for (x, v) in sets do
    unless u.isConst x && u.writesOf x == 1 && !inside.contains x do continue
    let isFunction := v matches .func _
    let n := u.readsOf x
    let isGood :=
      if isFunction then n == 1
      else isTimeless u v && (match v with | .name _ => true | _ => let l := lengthOf v; n * l ≤ n + l + 3)
    -- One that stands in its own value would be put there again and again.
    unless isGood && occurs x v == 0 do continue
    -- One that stands in another one waits for the next round.
    let names := (Usage.ofScript [.expr v]).reads.keys
    if names.any to.contains || to.toList.any fun (_, w) => occurs x w > 0 then continue
    to := to.insert x v
    inside := inside.insertMany names
  return if to.isEmpty then ss else ss.map (substStmt (to[·]?))

/-! ## All of it -/

/-- One round: names of their own, one list of variables for each function, and every rewrite once. -/
def round (lib : Liberties) (ss : Script) : Script :=
  let ss := Hoist.script lib.arrows (resolve ss).1
  let c := Ctx.of ss lib
  let ss := inlined c ss
  let c := Ctx.of ss lib
  let directives := ss.takeWhile (· matches .directive _)
  let (vars, body) := variablesOf (ss.drop directives.length)
  let (body, added) := (stmts c body).run []
  let present := namesIn body
  let vars := (vars ++ added).eraseDups.filter present.contains
  directives ++ declaring vars body

/-- A script in its simplest form, with names of their own for all variables. One that gets longer and longer stays as it is. -/
partial def simplify (lib : Liberties) (ss : Script) (rounds : Nat := 30) : Script :=
  let ss' := round lib ss
  if rounds == 0 || ss' == ss then ss'
  else if rounds < 20 && (Facts.Syntax.print ss').length > 2 * (Facts.Syntax.print ss).length + 100 then ss
  else simplify lib ss' (rounds - 1)

end Minify.Search
