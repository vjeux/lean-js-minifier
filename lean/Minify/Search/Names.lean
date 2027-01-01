import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Utf16
import Facts.Syntax.Print
import Facts.Syntax.Walk
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Scopes and names

`resolve` finds out what each name of a script stands for, and gives every variable a name of its own, so that code can be moved without one variable hiding another.
`named` gives them short names again: two variables that are never seen in the same place can have the same one (spec 040 FR2 T3), and properties get short names, too
(T4). A variable that is put into a property likes to have its name, since `{t: t}` is `{t}`.

Nothing here is trusted: it goes by the text of the script alone, and whether the result behaves the same is for the check to say (spec 001 DEC-3).
-/

namespace Minify.Search

open Ecma Facts.Syntax
open Facts (Source)

abbrev Names := Std.HashMap String String
abbrev NameSet := Std.HashSet String

/-! ## Names that are bound -/

mutual
/-- The names that a pattern binds. -/
partial def patternNames : Pattern → List String
  | .target (.name x) => [x]
  | .target _ => []
  | .object ps rest => (ps.flatMap fun | .mk _ p _ => patternNames p) ++ (rest.map patternNames).getD []
  | .array ps rest => slotNames ps ++ (rest.map patternNames).getD []
partial def slotNames (ps : List Slot) : List String := ps.flatMap fun
  | .slot p _ => patternNames p
  | .hole => []
end

/-- The names that statements bind in the function around them: those of `var`, and of functions, which Annex B makes visible outside of their blocks. -/
partial def varNames (ss : List Stmt) : List String := ss.flatMap one
where
  one : Stmt → List String
    | .decl .var ds => slotNames ds
    | .func f => f.name.toList
    | .block ss => varNames ss
    | .if_ _ a b => one a ++ (b.map one).getD []
    | .for_ start _ _ s => (start.map one).getD [] ++ one s
    | .forIn start _ s | .forOf _ start _ s => (match start with | .decl .var p _ => patternNames p | _ => []) ++ one s
    | .while_ _ s | .doWhile s _ | .labelled _ s | .with_ _ s | .exportDecl s | .exportDefault s => one s
    | .try_ b h f => varNames b ++ (h.map fun h => varNames h.body).getD [] ++ (f.map varNames).getD []
    | .switch _ cs => cs.flatMap fun c => varNames c.body
    | _ => []

/-- The names that statements bind in the block that they are in. -/
def lexicalNames (ss : List Stmt) : List String := ss.flatMap one
where
  one : Stmt → List String
    | .decl .var _ => []
    | .decl _ ds => slotNames ds
    | .class_ c => c.name.toList
    | .importFrom ns _ _ => ns.default_.toList ++ ns.all.toList ++ ((ns.some_.map fun xs => xs.map (·.2)).getD [])
    | .exportDecl s | .exportDefault s => match s with
      | .decl .var _ => []
      | .decl _ ds => slotNames ds
      | .class_ c => c.name.toList
      | _ => []
    | _ => []

/-! ## What names stand for -/

/-- A variable that is declared has a name with this sign at its end, and a parameter that calls give a value hasn't. So a declared variable is still known as one when it
has become a parameter that nobody gives a value: `(a) => { var b; … }` is `(a, b) => …`. -/
def isLocal (x : String) : Bool := x.endsWith "'"

/-- How many of the last parameters of a function are variables. -/
def localsOf (f : Func) : Nat := (f.params.reverse.takeWhile fun | .slot (.target (.name x)) none => isLocal x | _ => false).length

/-- A variable: the scope that it belongs to, and the scopes where its name stands, each as often as it does. -/
structure Variable where
  scope : Nat
  uses : Array Nat := #[]

/-- What is known of the names of a script. Scope 0 is the script. -/
structure Scopes where
  parents : Array Nat := #[0]
  variables : Std.HashMap String Variable := {}
  /-- The names of variables in the order in which they were bound. -/
  order : Array String := #[]
  /-- The names that nothing in the script binds, and where they stand. -/
  free : Std.HashMap String (Array Nat) := {}
  /-- Names that no new variable gets. -/
  taken : NameSet := {}

namespace Resolve

abbrev R := StateM Scopes

/-- The names that are seen from a place, the innermost ones first, each with the name that is its own. -/
structure Env where
  scope : Nat := 0
  seen : List (Std.HashMap String String) := []

def Env.find? (e : Env) (x : String) : Option String := e.seen.findSome? (·[x]?)

/-- The name that a variable had in the text. -/
def baseOf (x : String) : String := (((x.splitOn "%").headD x).dropEndWhile (· == '\'')).toString

def unique (x : String) (isDeclared : Bool) : R String := do
  let base := baseOf x
  let sign := if isDeclared || isLocal x then "'" else ""
  let taken := (← get).taken
  let mut y := base ++ sign
  let mut n := 1
  while taken.contains y || y.isEmpty do
    n := n + 1
    y := s!"{base}%{n}{sign}"
  modify fun s => { s with taken := s.taken.insert y }
  return y

/-- A scope in `e` with these names: those that are given a value where it begins, and those that are declared in it. -/
def scope (e : Env) (params own : List String) : R Env := do
  let n := (← get).parents.size
  modify fun s => { s with parents := s.parents.push e.scope }
  let mut map := {}
  for (x, isDeclared) in params.map (·, false) ++ own.map (·, true) do
    unless map.contains x do
      let y ← unique x isDeclared
      map := map.insert x y
      modify fun s => { s with variables := s.variables.insert y { scope := n }, order := s.order.push y }
  return ⟨n, map :: e.seen⟩

/-- What a name stands for, which is noted. -/
def use (e : Env) (x : String) : R String := do
  match e.find? x with
  | some y =>
    modify fun s => { s with variables := s.variables.modify y fun v => { v with uses := v.uses.push e.scope } }
    return y
  | none =>
    modify fun s => { s with free := s.free.insert x ((s.free.getD x #[]).push e.scope) }
    return x

mutual

partial def visit (e : Env) : Visit R where
  expr := expr e
  stmt := stmt e
  stmts ss := do list (← scope e [] (lexicalNames ss)) ss
  target
    | .name x => .name <$> use e x
    | t => (visit e).inExpr t

partial def list (e : Env) (ss : List Stmt) : R (List Stmt) := ss.mapM (stmt e)

partial def expr (e : Env) : Expr → R Expr
  | .name x => .name <$> use e x
  | .func f => do
    match f.name with
    | none => .func <$> func e f none
    | some x =>
      let e ← scope e [x] []
      .func <$> func e f (← use e x)
  | .class_ c => do
    match c.name with
    | none => .class_ <$> class_ e c
    | some x =>
      let e ← scope e [x] []
      let x ← use e x
      return .class_ { ← class_ e c with name := some x }
  | .object ps => .object <$> ps.mapM fun
    | .method k kind f => do return .method (← (visit e).key k) kind (← func e f none)
    | p => (visit e).property p
  | x => (visit e).inExpr x

partial def class_ (e : Env) (c : Class) : R Class := do
  return { c with
    extends_ := ← c.extends_.mapM (expr e)
    elements := ← c.elements.mapM fun
      | .method s k kind f => do return .method s (← (visit e).key k) kind (← func e f none)
      | .field s k init => do return .field s (← (visit e).key k) (← init.mapM (expr (← scope e [] [])))
      | .block ss => do return .block (← list (← scope e [] (varNames ss ++ lexicalNames ss)) ss) }

/-- The inside of a function. -/
partial def func (e : Env) (f : Func) (name : Option String) : R Func := do
  let e ← scope e (slotNames f.params ++ (f.rest.map patternNames).getD []) (varNames f.body ++ lexicalNames f.body)
  let params ← (visit e).slots f.params
  let rest ← (visit e).patternMaybe f.rest
  return { f with name, params, rest, body := ← list e f.body }

partial def stmt (e : Env) : Stmt → R Stmt
  | .func f => do .func <$> func e f (← f.name.mapM (use e))
  | .class_ c => do
    let name ← c.name.mapM (use e)
    return .class_ { ← class_ e c with name }
  | s@(.for_ (some (.decl kind ds)) ..) => do (visit (← if kind == .var then pure e else scope e [] (slotNames ds))).inStmt s
  | s@(.forIn (.decl kind p _) ..) | s@(.forOf _ (.decl kind p _) ..) => do (visit (← if kind == .var then pure e else scope e [] (patternNames p))).inStmt s
  | .try_ body handler finalizer => do
    let body ← (visit e).stmts body
    let handler ← handler.mapM fun h => do
      let e ← scope e ((h.param.map patternNames).getD []) []
      return ⟨← (visit e).patternMaybe h.param, ← (visit e).stmts h.body⟩
    return .try_ body handler (← finalizer.mapM (visit e).stmts)
  | .switch x cases => do
    let x ← expr e x
    let e ← scope e [] (lexicalNames (cases.flatMap (·.body)))
    return .switch x (← cases.mapM fun c => do return ⟨← c.test.mapM (expr e), ← list e c.body⟩)
  | .exportNames names none as => do .exportNames (← names.mapM fun (x, y) => return (← use e x, y)) none <$> pure as
  | .importFrom ns m as => do
    let some_ ← ns.some_.mapM fun xs => xs.mapM fun (x, y) => return (x, ← use e y)
    return .importFrom ⟨← ns.default_.mapM (use e), ← ns.all.mapM (use e), some_⟩ m as
  | s => (visit e).inStmt s

end

partial def script (ss : Script) (taken : NameSet) : Script × Scopes :=
  (do list (← names) ss : R Script).run { taken }
where
  /-- The names of the script are in scope 0. -/
  names : R Env := do
    let mut map := {}
    for x in varNames ss ++ lexicalNames ss do
      unless map.contains x do
        let y ← unique x true
        map := map.insert x y
        modify fun s => { s with variables := s.variables.insert y { scope := 0 }, order := s.order.push y }
    return ⟨0, [map]⟩

end Resolve

/-- A script in which every variable has a name of its own, and what its names stand for. One that is free in the script keeps its name, and no variable gets that. -/
def resolve (ss : Script) : Script × Scopes :=
  let free := (Resolve.script ss {}).2.free
  Resolve.script ss (.ofList free.keys)

/-- Whether a function, or an arrow function in it, looks at the function's `arguments`. -/
def looksAtArguments (f : Func) : Bool := (Resolve.script [.expr (.func { f with arrow := false })] {}).2.free.contains "arguments"

/-! ## Other names for variables -/

mutual
/-- A script with names from a table. Labels and private names have tables of their own. -/
partial def toNames (to labels hidden : Names) : Visit Id where
  expr := renameExpr to labels hidden
  stmt := renameStmt to labels hidden
  stmts ss := ss.map (renameStmt to labels hidden)
  target
    | .name x => .name (to.getD x x)
    | t => renameExpr to labels hidden t
partial def renameKey (hidden : Names) : Key → Key
  | .hidden x => .hidden (hidden.getD x x)
  | k => k
partial def renameExpr (to labels hidden : Names) (e : Expr) : Expr :=
  let v := toNames to labels hidden
  match e with
  | .name x => .name (to.getD x x)
  | .func f => .func { v.func f with name := f.name.map fun x => to.getD x x }
  | .class_ c => .class_ (renameClass to labels hidden c)
  | .member e opt k => .member (renameExpr to labels hidden e) opt (renameKey hidden (v.key k))
  | .hasPrivate x e => .hasPrivate (hidden.getD x x) (renameExpr to labels hidden e)
  | e => v.inExpr e
partial def renameClass (to labels hidden : Names) (c : Class) : Class :=
  let c := (toNames to labels hidden).class_ c
  { c with
    name := c.name.map fun x => to.getD x x
    elements := c.elements.map fun
      | .method s k kind f => .method s (renameKey hidden k) kind f
      | .field s k init => .field s (renameKey hidden k) init
      | m => m }
partial def renameStmt (to labels hidden : Names) (s : Stmt) : Stmt :=
  let v := toNames to labels hidden
  match s with
  | .func f => .func { v.func f with name := f.name.map fun x => to.getD x x }
  | .class_ c => .class_ (renameClass to labels hidden c)
  | .labelled l s => .labelled (labels.getD l l) (renameStmt to labels hidden s)
  | .break_ (some l) => .break_ (some (labels.getD l l))
  | .continue_ (some l) => .continue_ (some (labels.getD l l))
  | .importFrom ns m as => .importFrom ⟨ns.default_.map fun x => to.getD x x, ns.all.map fun x => to.getD x x, ns.some_.map fun xs => xs.map fun (x, y) => (x, to.getD y y)⟩ m as
  | .exportNames names none as => .exportNames (names.map fun (x, y) => (to.getD x x, y)) none as
  | s => v.inStmt s
end

/-- The words that no variable can be called. -/
def reserved : NameSet := .ofList ["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum",
  "export", "extends", "false", "finally", "for", "function", "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true",
  "try", "typeof", "var", "void", "while", "with", "yield", "let", "static", "implements", "interface", "package", "private", "protected", "public", "arguments",
  "eval", "async", "of", "get", "set"]

def firstUnits : Array Char := "etnrisoaclduhmpfgbyvwkxjqzTSARECOINMLDPBFHUVGWKYXJQZ_$".toList.toArray
def laterUnits : Array Char := firstUnits ++ "0123456789".toList.toArray

/-- The name with a number: all of one unit first, then of two, and so on. -/
partial def nameAt (n : Nat) : String :=
  if n < firstUnits.size then toString firstUnits[n]!
  else
    let m := n - firstUnits.size
    more (m / firstUnits.size) (toString firstUnits[m % firstUnits.size]!)
where
  more (n : Nat) (acc : String) : String :=
    let acc := acc.push laterUnits[n % laterUnits.size]!
    if n < laterUnits.size then acc else more (n / laterUnits.size - 1) acc

/-- The first name of `nameAt` that isn't taken. -/
partial def firstFree (taken : String → Bool) (n : Nat := 0) : String :=
  let x := nameAt n
  if taken x then firstFree taken (n + 1) else x

/-- The scopes where the name of a variable has to mean it: where it stands, and all around that, up to where it is bound. -/
partial def reachOf (parents : Array Nat) (v : Variable) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert v.scope
  for s in v.uses do
    let mut s := s
    while !seen.contains s do
      seen := seen.insert s
      s := parents[s]!
  return seen.toList

/-- Short names for the variables of a script, those that stand most often first. `likes` has pairs of a property and a variable that is put into it: two variables for
one property get the same name where they can. Those in `kept` keep the names that they
had in the text. -/
def variableNames (s : Scopes) (likes : List (String × String)) (kept : List String := []) : Names := Id.run do
  let n := s.parents.size
  let mut taken : Array NameSet := .replicate n {}
  for (x, uses) in s.free do
    for t in reachOf s.parents { scope := 0, uses } do taken := taken.modify t (·.insert x)
  let mut names : Names := {}
  for x in kept do
    names := names.insert x (Resolve.baseOf x)
    for t in reachOf s.parents (s.variables.getD x { scope := 0 }) do taken := taken.modify t (·.insert (Resolve.baseOf x))
  let mut ofProperty : Std.HashMap String (List String) := {}
  let liked : Std.HashMap String String := .ofList (likes.map fun (p, v) => (v, p))
  let all := (s.order.toList.map fun x => (x, s.variables.getD x { scope := 0 })).mergeSort fun a b => a.2.uses.size ≥ b.2.uses.size
  for (x, v) in all do
    if kept.contains x then continue
    let reach := reachOf s.parents v
    let isTaken (y : String) : Bool := reserved.contains y || reach.any fun t => taken[t]!.contains y
    let y := match (liked[x]?.bind fun p => (ofProperty.getD p []).find? fun y => !isTaken y) with
      | some y => y
      | none => firstFree isTaken
    for t in reach do taken := taken.modify t (·.insert y)
    names := names.insert x y
    if let some p := liked[x]? then ofProperty := ofProperty.insert p (ofProperty.getD p [] ++ [y])
  return names

/-! ## Properties -/

/-- The String keys of a table of properties. -/
partial def keyOf : Notation.PropertyDef → Option String
  | .data (.string s) .. | .accessor (.string s) .. => some (Source.toText s.units)
  | .only _ _ p => keyOf p
  | _ => none

/-- The names of the standard's own properties, and those that its steps read or make without a table for them. -/
def standardNames : NameSet := Id.run do
  let mut out : NameSet := {}
  for (_, i) in Gen.Es2026.AnnexB.program.intrinsics.toList do
    for p in i.properties do
      if let some k := keyOf p then out := out.insert k
  for p in Gen.Es2026.AnnexB.program.globals do
    if let some k := keyOf p then out := out.insert k
  return out.insertMany ["length", "name", "prototype", "constructor", "value", "done", "get", "set", "enumerable", "configurable", "writable", "next", "return", "throw",
    "then", "raw", "index", "input", "groups", "indices", "message", "cause", "errors", "error", "suppressed", "stack", "callee", "caller", "arguments",
    "toJSON", "proxy", "revoke", "promise", "resolve", "reject", "status", "reason", "print", "default", "__proto__"]

/-- What the names of properties are in a script. -/
structure Properties where
  counts : Std.HashMap String Nat := {}
  order : Array String := #[]
  hidden : Std.HashMap String Nat := {}
  labels : Array String := #[]
  /-- The words in Strings and templates, which could be names of properties. -/
  quoted : NameSet := {}
  /-- Names that the script gives to properties of its own objects. -/
  defined : NameSet := {}
  likes : List (String × String) := []

namespace Properties

abbrev C := StateM Properties

def note (x : String) : C Unit := modify fun s =>
  { s with counts := s.counts.insert x (s.counts.getD x 0 + 1), order := if s.counts.contains x then s.order else s.order.push x }

def quote (us : Units) : C Unit := modify fun s =>
  let words := ((Source.toText us).toList.splitBy fun a b => isIn a == isIn b).filter fun w => w.head?.any isIn
  { s with quoted := words.foldl (fun q w => q.insert (.ofList w)) s.quoted }
where
  isIn (c : Char) : Bool := Print.isWord c.toNat

def define : Key → C Unit
  | .name x => modify fun s => { s with defined := s.defined.insert x }
  | _ => pure ()

def key : Key → C Unit
  | .name x => note x
  | .hidden x => modify fun s => { s with hidden := s.hidden.insert x (s.hidden.getD x 0 + 1) }
  | .computed _ => pure ()

mutual
partial def visit (_ : Unit) : Visit C where
  expr := expr
  stmt := stmt
  stmts ss := ss.mapM stmt
  target := expr
partial def pattern (p : Pattern) : C Unit := do
  match p with
  | .object ps rest =>
    for .mk k p _ in ps do
      key k
      if let (.name x, .target (.name v)) := (k, p) then modify fun s => { s with likes := (x, v) :: s.likes }
      pattern p
    rest.forM pattern
  | .array ps rest => slots ps; rest.forM pattern
  | .target _ => pure ()
partial def slots (ps : List Slot) : C Unit := ps.forM fun
  | .slot p _ => pattern p
  | .hole => pure ()
partial def func (f : Func) : C Unit := do slots f.params; f.rest.forM pattern
partial def class_ (c : Class) : C Unit := do
  for m in c.elements do
    match m with
    | .method _ k _ f => key k; define k; func f
    | .field _ k _ => key k; define k
    | .block _ => pure ()
partial def expr (e : Expr) : C Expr := do
  match e with
  | .assign _ (.target (.member .this _ k)) _ => define k
  | _ => pure ()
  match e with
  | .str us => quote us
  | .template ts _ => ts.forM quote
  | .tagged _ ts _ => ts.forM quote
  | .func f => func f
  | .class_ c => class_ c
  | .assign _ p _ => pattern p
  | .member _ _ k => key k
  | .hasPrivate x _ => key (.hidden x)
  | .object ps =>
    for p in ps do
      match p with
      | .value k e =>
        key k
        define k
        if let (.name x, .name v) := (k, e) then modify fun s => { s with likes := (x, v) :: s.likes }
      | .method k _ f => key k; define k; func f
      | .spread _ => pure ()
  | _ => pure ()
  (visit ()).inExpr e
partial def stmt (s : Stmt) : C Stmt := do
  match s with
  | .decl _ ds => slots ds
  | .func f => func f
  | .class_ c => class_ c
  | .forIn (.decl _ p _) .. | .forOf _ (.decl _ p _) .. | .forIn (.assign p) .. | .forOf _ (.assign p) .. => pattern p
  | .try_ _ (some h) _ => h.param.forM pattern
  | .labelled l _ => modify fun s => { s with labels := s.labels.push l }
  | _ => pure ()
  (visit ()).inStmt s
end

def ofScript (ss : Script) : Properties := ((ss.forM fun s => discard (stmt s)).run {}).2

end Properties

mutual
/-- A script with other names for its properties. -/
partial def rekeying (to : Names) : Visit Id where
  expr := rekeyExpr to
  stmt s := (rekeying to).inStmt (rekeyStmt to s)
  stmts ss := ss.map fun s => (rekeying to).inStmt (rekeyStmt to s)
  target := rekeyExpr to
partial def rekey (to : Names) : Key → Key
  | .name x => .name (to.getD x x)
  | k => k
partial def rekeyPattern (to : Names) : Pattern → Pattern
  | .object ps rest => .object (ps.map fun | .mk k p init => .mk (rekey to k) (rekeyPattern to p) init) (rest.map (rekeyPattern to))
  | .array ps rest => .array (rekeySlots to ps) (rest.map (rekeyPattern to))
  | p => p
partial def rekeySlots (to : Names) (ps : List Slot) : List Slot := ps.map fun
  | .slot p init => .slot (rekeyPattern to p) init
  | .hole => .hole
partial def rekeyFunc (to : Names) (f : Func) : Func := { f with params := rekeySlots to f.params, rest := f.rest.map (rekeyPattern to) }
partial def rekeyClass (to : Names) (c : Class) : Class :=
  { c with elements := c.elements.map fun
      | .method s k kind f => .method s (rekey to k) kind (rekeyFunc to f)
      | .field s k init => .field s (rekey to k) init
      | m => m }
partial def rekeyExpr (to : Names) (e : Expr) : Expr :=
  (rekeying to).inExpr <| match e with
  | .member e opt k => .member e opt (rekey to k)
  | .object ps => .object <| ps.map fun
    | .value k e => .value (rekey to k) e
    | .method k kind f => .method (rekey to k) kind (rekeyFunc to f)
    | p => p
  | .func f => .func (rekeyFunc to f)
  | .class_ c => .class_ (rekeyClass to c)
  | .assign op p e => .assign op (rekeyPattern to p) e
  | e => e
partial def rekeyStmt (to : Names) : Stmt → Stmt
  | .decl kind ds => .decl kind (rekeySlots to ds)
  | .func f => .func (rekeyFunc to f)
  | .class_ c => .class_ (rekeyClass to c)
  | .forIn start e s => .forIn (rekeyStart to start) e s
  | .forOf a start e s => .forOf a (rekeyStart to start) e s
  | .try_ b (some h) f => .try_ b (some { h with param := h.param.map (rekeyPattern to) }) f
  | s => s
partial def rekeyStart (to : Names) : ForStart → ForStart
  | .decl kind p init => .decl kind (rekeyPattern to p) init
  | .assign p => .assign (rekeyPattern to p)
end

/-- Which properties get short names. -/
inductive Properties.Choice where
  | none
  /-- Those that the script gives to objects that it makes itself. -/
  | own
  | all
  /-- These, whatever they are. -/
  | only (names : List String)
deriving BEq, Hashable, Repr, Inhabited

/-- Short names for the properties of a script, those that stand most often first. One that the standard has, or that a String has in it, keeps its name. `wishes` are
names of variables that are put into a property. -/
def propertyNames (ps : Properties) (variables : Names) (choice : Properties.Choice) : Names := Id.run do
  if choice == .none then return {}
  let standard := standardNames
  let isKept (x : String) : Bool := match choice with
    | .own => standard.contains x || ps.quoted.contains x || !ps.defined.contains x
    -- A name that the search has made is for nobody else.
    | .only names => !names.contains x && !x.startsWith "%"
    | _ => standard.contains x || ps.quoted.contains x
  let mut taken : NameSet := standard.insertMany (ps.order.toList.filter isKept)
  let mut wishes : Std.HashMap String (List String) := {}
  for (p, v) in ps.likes do
    if let some y := variables[v]? then wishes := wishes.insert p (y :: wishes.getD p [])
  let mut names : Names := {}
  let all := (ps.order.toList.filter fun x => !isKept x).mergeSort fun a b => ps.counts.getD a 0 ≥ ps.counts.getD b 0
  -- Those with a wish come first, as another property could take the name.
  for x in all.filter wishes.contains ++ all.filter fun x => !wishes.contains x do
    let wished := (wishes.getD x []).filter fun y => !taken.contains y
    let best := wished.foldl (fun (b : Option (String × Nat)) y => let n := wished.count y; if b.any (·.2 ≥ n) then b else some (y, n)) none
    let y := (best.map (·.1)).getD (firstFree taken.contains)
    let y := if y.length > x.length then x else y
    taken := taken.insert y
    names := names.insert x y
  return names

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

/-! ## All together -/

/-- Which names get short. Those of variables all do. -/
structure Naming where
  properties : Properties.Choice := .all
deriving BEq, Hashable, Repr, Inhabited

/-- A script with short names. -/
def named (ss : Script) (how : Naming := {}) : Script :=
  let (ss, scopes) := resolve ss
  let ps := Properties.ofScript ss
  -- Variables of the script are properties of the global object, and a script can ask that for one by its name.
  let asked := (varNames ss).filter fun x => ps.quoted.contains (Resolve.baseOf x) || ps.counts.contains (Resolve.baseOf x)
  let asksForGlobal := scopes.free.contains "globalThis" ||
    usesOwn { name := none, arrow := true, async := false, generator := false, params := [], rest := none, body := ss }
  let to := variableNames scopes ps.likes (if !asked.isEmpty && asksForGlobal then asked else [])
  let toKey := propertyNames ps to how.properties
  let hidden : Names := .ofList <| ((ps.hidden.toList.mergeSort fun a b => a.2 ≥ b.2).zipIdx).map fun ((x, _), i) => (x, nameAt i)
  let labels : Names := .ofList (ps.labels.toList.zipIdx.map fun (x, i) => (x, nameAt i))
  let ss := (rekeying toKey).stmts ss
  ss.map (renameStmt to labels hidden)

/-- The text of a script with short names. -/
def textOf (ss : Script) (how : Naming := {}) : Source := print (named ss how)

end Minify.Search
