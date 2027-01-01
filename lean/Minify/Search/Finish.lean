import Minify.Search.Simplify

/-!
# The last step before printing

What makes a script shorter without changing its shape: where the variables are declared, `!0` for `true`, a template or a sum for a text, a parameter that nobody uses (spec 040 FR2
T2, T5). It works on a script with its final names, so that it can measure what it prints.
-/

namespace Minify.Search

open Minify.Syntax

/-! ## Before the names -/

mutual
/-- `_=>` is shorter than `()=>`. -/
partial def blankVisit (_ : Unit) : Visit Id where
  expr := blankExpr
  stmt s := (blankVisit ()).inStmt s
  stmts ss := ss.map (blankVisit ()).inStmt
  target
    | .name x => .name x
    | e => blankExpr e
partial def blankExpr (e : Expr) : Expr :=
  match (blankVisit ()).inExpr e with
  | .func f => if f.arrow && !f.async && f.params.isEmpty && f.rest.isNone then .func { f with params := [.slot (.target (.name "_")) none] } else .func f
  | e => e
end

def blanked (ss : Script) : Script := ss.map (blankVisit ()).inStmt

/-! ## Texts -/

def sizeOfExpr (e : Expr) : Nat := (Minify.Syntax.print [.expr e]).length

/-- Whether an expression is a String for sure. -/
partial def isText : Expr → Bool
  | .str _ | .template .. | .unary .typeof _ => true
  | .binary .add a b => isText a || isText b
  | _ => false

/-- A sum with a String in it as a template. -/
def asTemplate (e : Expr) : Option Expr := do
  let parts := sumOf e
  let i ← parts.findIdx? isText
  let first := parts.take i
  let rest := parts.drop i
  let items := (if first.isEmpty then [] else [first.tail.foldl (.binary .add) (first.headD .undefined)]) ++ rest
  let mut texts : List Units := [[]]
  let mut es : List Expr := []
  for e in items do
    match e, texts with
    | .str s, t :: ts => texts := (t ++ s) :: ts
    | .template us fs, t :: ts =>
      texts := (us.tail.reverse ++ [t ++ us.headD []] ++ ts)
      es := fs.reverse ++ es
    | e, ts => texts := [] :: ts; es := e :: es
  return .template texts.reverse es.reverse

/-- A template as a sum. -/
def asSum (ts : List Units) (es : List Expr) : Option Expr := do
  let (t, ts) ← match ts with | t :: ts => some (t, ts) | [] => none
  let items := (es.zip ts).flatMap fun (e, t) => if t.isEmpty then [e] else [e, .str t]
  -- The first two have to make a String.
  let items := if t.isEmpty && ((items.take 2).any isText) then items else .str t :: items
  let level (e : Expr) : Expr := e
  match items.map level with
  | a :: rest => return rest.foldl (.binary .add) a
  | [] => none

mutual
partial def formVisit (templates : Bool) : Visit Id where
  expr := formExpr templates
  stmt s := (formVisit templates).inStmt s
  stmts ss := ss.map (formVisit templates).inStmt
  target
    | .name x => .name x
    | e => (formVisit templates).inExpr e
/-- An expression with the shortest forms of what it says. Without `templates` a sum stays one. -/
partial def formExpr (templates : Bool) (e : Expr) : Expr :=
  match e with
  | .bool b => .unary .not (.num (if b then 0 else 1))
  | .binary .add _ _ =>
    -- The parts first, so that a sum is looked at as a whole.
    let parts := (sumOf e).map (formExpr templates)
    let e := parts.tail.foldl (.binary .add) (parts.headD .undefined)
    match asTemplate e with
    | some t => if templates && sizeOfExpr t ≤ sizeOfExpr e then t else e
    | none => e
  | .template ts es =>
    let es := es.map (formExpr templates)
    match asSum ts es with
    | some s => if sizeOfExpr s < sizeOfExpr (.template ts es) then s else .template ts es
    | none => .template ts es
  | e => (formVisit templates).inExpr e
end

/-! ## Where variables are declared -/

def sizeOfStmts (ss : List Stmt) : Nat := (Minify.Syntax.print ss).length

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

/-- The assignment to a variable of the list that an expression does before anything else, and the expression without it. -/
partial def pulledOut (vars : List String) (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .assign none (.target (.name x)) v => match pulledOut vars v with
    | some (a, v) => some (a, .assign none (.target (.name x)) v)
    | none => if vars.contains x then some (e, .name x) else none
  | .member o opt k => (pulledOut vars o).map fun (a, o) => (a, .member o opt k)
  | .call (.name f) opt (.expr a :: as) => (pulledOut vars a).map fun (b, a) => (b, .call (.name f) opt (.expr a :: as))
  | .call f opt as => (pulledOut vars f).map fun (a, f) => (a, .call f opt as)
  | .binary op a b => (pulledOut vars a).map fun (x, a) => (x, .binary op a b)
  | .unary op a => if op == .delete || op == .typeof then none else (pulledOut vars a).map fun (x, a) => (x, .unary op a)
  | .cond c a b => (pulledOut vars c).map fun (x, c) => (x, .cond c a b)
  | .assign none (.target (.member o opt k)) v => (pulledOut vars o).map fun (a, o) => (a, .assign none (.target (.member o opt k)) v)
  | .template ts (e :: es) => (pulledOut vars e).map fun (a, e) => (a, .template ts (e :: es))
  | .array (.expr e :: es) => (pulledOut vars e).map fun (a, e) => (a, .array (.expr e :: es))
  | _ => none

/-- Expressions with such assignments in front of them. -/
partial def allPulled (vars : List String) : List Expr → List Expr
  | [] => []
  | e :: es => match e with
    | .assign none (.target (.name _)) _ => e :: allPulled vars es
    | _ => match pulledOut vars e with
      | some (a, .name _) => a :: allPulled vars es
      | some (a, e) => a :: allPulled vars (e :: es)
      | none => e :: allPulled vars es

/-- An assignment to variables of a list, as a declaration. -/
def declared? (vars : List String) : Expr → Option (List String × Slot)
  | .assign none p v =>
    let names := patternNames p
    let isPlain := match p with
      | .target (.name _) => true
      | .target _ => false
      | _ => true
    if isPlain && !names.isEmpty && names.all vars.contains then some (names, .slot p (some v)) else none
  | _ => none

/-- Assignments in a list as declarations. What is evaluated between two of them goes into the value of the second one. -/
def declaredIn (vars : List String) (es : List Expr) : Option (List String × List Slot) := Id.run do
  let mut names : List String := []
  let mut slots : List Slot := []
  let mut between : List Expr := []
  for e in es do
    match declared? vars e with
    | some (xs, .slot p (some v)) =>
      slots := slots ++ [.slot p (some (seqOf (between ++ partsOf v)))]
      names := names ++ xs
      between := []
    | _ => between := between ++ [e]
  return if between.isEmpty && !slots.isEmpty then some (names, slots) else none

/-- The ways to declare variables in a list of statements, as whole lists. -/
def declarations (vars : List String) (body : List Stmt) : List (List Stmt) :=
  let pulled := body.flatMap fun s => match headOf s with
    | some (es, rebuild) => let es' := allPulled vars es; if es' == es then [s] else rebuild es'
    | none => [s]
  go body ++ if pulled == body then [] else go pulled
where go (body : List Stmt) : List (List Stmt) := Id.run do
  let plain (xs : List String) : List Slot := xs.map fun x => .slot (.target (.name x)) none
  let mut out := [.decl .var (plain vars) :: body]
  for (s, k) in body.zipIdx do
    let before := body.take k
    let after := body.drop (k + 1)
    match s with
    | .for_ none t st b => out := (before ++ [.for_ (some (.decl .var (plain vars))) t st b] ++ after) :: out
    | .forIn (.assign p) e b =>
      if p matches .target (.member ..) then pure () else
        let names := patternNames p
        let others := vars.filter fun x => !names.contains x
        if names.all vars.contains then
          out := ((if others.isEmpty then [] else [.decl .var (plain others)]) ++ before ++ [.forIn (.decl .var p none) e b] ++ after) :: out
    | .forOf a (.assign p) e b =>
      if p matches .target (.member ..) then pure () else
        let names := patternNames p
        let others := vars.filter fun x => !names.contains x
        if names.all vars.contains then
          out := ((if others.isEmpty then [] else [.decl .var (plain others)]) ++ before ++ [.forOf a (.decl .var p none) e b] ++ after) :: out
    | _ => pure ()
    let some (es, rebuild) := headOf s | continue
    let n := es.length
    let isWhole := s matches .expr _ | .for_ ..
    for i in [0:n] do
      unless (es[i]?.bind (declared? vars)).isSome do continue
      if i > 0 && (es[i - 1]?.bind (declared? vars)).isSome && i > 1 then continue
      for j in [i + 1:n + 1] do
        -- The run ends where no assignment follows, or at the last one of all.
        unless (es[j - 1]?.bind (declared? vars)).isSome && !(es[j]?.bind (declared? vars)).isSome do continue
        if j == n && !isWhole then continue
        if let some (names, slots) := declaredIn vars ((es.drop i).take (j - i)) then
          let others := vars.filter fun x => !names.contains x
          let decl : Stmt := .decl .var (slots ++ plain others)
          let first := headed (es.take i)
          match s with
          | .for_ _ t st b =>
            if j == n then out := (before ++ first ++ [.for_ (some decl) t st b] ++ after) :: out
            else out := (before ++ first ++ [decl] ++ rebuild (es.drop j) ++ after) :: out
          | _ => out := (before ++ first ++ [decl] ++ rebuild (es.drop j) ++ after) :: out
  return out

/-- The shortest way to declare the variables of a function. -/
def placed (ss : List Stmt) : List Stmt :=
  let directives := ss.takeWhile (· matches .directive _)
  let (vars, body) := variablesOf (ss.drop directives.length)
  if vars.isEmpty then ss else
  let best := (declarations vars body).foldl (init := none) fun (best : Option (Nat × List Stmt)) ss =>
    let n := sizeOfStmts ss
    if best.any (·.1 ≤ n) then best else some (n, ss)
  directives ++ (best.map (·.2)).getD (ss.drop directives.length)

mutual
partial def placeVisit (_ : Unit) : Visit Id where
  expr := placeExpr
  stmt s := placeStmt s
  stmts ss := ss.map placeStmt
  target := placeExpr
partial def placeFunc (f : Func) : Func :=
  let f : Func := (placeVisit ()).func f
  { f with body := placed f.body }
partial def placeExpr (e : Expr) : Expr :=
  match e with
  | .func f => .func (placeFunc f)
  | .object ps => .object <| ps.map fun
    | .method k kind f => .method ((placeVisit ()).key k) kind (placeFunc f)
    | p => (placeVisit ()).property p
  | .class_ c => .class_ (placeClass c)
  | e => (placeVisit ()).inExpr e
partial def placeClass (c : Class) : Class :=
  { c with
    extends_ := c.extends_.map placeExpr
    elements := c.elements.map fun
      | .method s k kind f => .method s ((placeVisit ()).key k) kind (placeFunc f)
      | .block ss => .block (placed (ss.map placeStmt))
      | m => (placeVisit ()).element m }
partial def placeStmt (s : Stmt) : Stmt :=
  match s with
  | .func f => .func (placeFunc f)
  | .class_ c => .class_ (placeClass c)
  | s => (placeVisit ()).inStmt s
end

/-- A script with its final names as it is printed. -/
def finished (ss : Script) (templates : Bool := true) : Script := placed ((ss.map (formVisit templates).inStmt).map placeStmt)

/-- The text of a simple script. -/
def textFor (lib : Liberties) (ss : Script) (how : Naming := {}) (templates : Bool := true) : Source :=
  print (finished (named (if lib.parameters then blanked ss else ss) how) templates)

end Minify.Search
