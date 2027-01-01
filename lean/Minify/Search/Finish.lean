import Minify.Search.Simplify

/-!
# The last step before printing

What makes a script shorter without changing its shape: where the variables are declared, `!0` for `true`, a template or a sum for a text, a parameter that nobody uses
(spec 040 FR2 T2, T5). It works on a script with its final names, so that it can measure what it prints.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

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

def sizeOfExpr (e : Expr) : Nat := (Facts.Syntax.print [.expr e]).length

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

def sizeOfStmts (ss : List Stmt) : Nat := (Facts.Syntax.print ss).length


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

/-- A way to declare variables in a list of statements: what comes in front of it, and what one of them becomes. -/
structure Declared where
  front : List Stmt := []
  place : Nat
  new : List Stmt

/-- Where a declaration of variables can be. -/
inductive Where where
  | anywhere
  /-- Not in the head of a loop, which has such variables for itself. -/
  | outside
  /-- And nothing before it speaks of them. -/
  | first
deriving BEq, Hashable, Inhabited

/-- The ways to declare variables in a list of statements. -/
def declarations (vars : List String) (body : List Stmt) (at_ : Where := .anywhere) : List Declared := Id.run do
  let plain (xs : List String) : List Slot := xs.map fun x => .slot (.target (.name x)) none
  let known : NameSet := .ofList vars
  let speaks (s : Stmt) : Bool := (namesIn [s]).toList.any known.contains
  let mut out : List Declared := [⟨[.decl .var (plain vars)], body.length, []⟩]
  for (s, k) in body.zipIdx do
    let front (xs : List String) : List Stmt := if xs.isEmpty then [] else [.decl .var (plain xs)]
    match if at_ == .anywhere then s else .empty with
    | .for_ none t st b => out := ⟨[], k, [.for_ (some (.decl .var (plain vars))) t st b]⟩ :: out
    | .forIn (.assign p) e b =>
      if p matches .target (.member ..) then pure () else
        let names := patternNames p
        if names.all vars.contains then out := ⟨front (vars.filter fun x => !names.contains x), k, [.forIn (.decl .var p none) e b]⟩ :: out
    | .forOf a (.assign p) e b =>
      if p matches .target (.member ..) then pure () else
        let names := patternNames p
        if names.all vars.contains then out := ⟨front (vars.filter fun x => !names.contains x), k, [.forOf a (.decl .var p none) e b]⟩ :: out
    | _ => pure ()
    let some (es, rebuild) := headOf s | if at_ == .first && speaks s then return out else continue
    let n := es.length
    let isWhole := s matches .expr _ | .for_ ..
    for i in [0:n] do
      unless (es[i]?.bind (declared? vars)).isSome do
        if at_ == .first && (es[i]?.map (speaks <| .expr ·)).getD false then return out
        continue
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
            if j == n && at_ == .anywhere then out := ⟨[], k, first ++ [.for_ (some decl) t st b]⟩ :: out
            else out := ⟨[], k, first ++ [decl] ++ rebuild (es.drop j)⟩ :: out
          | _ => out := ⟨[], k, first ++ [decl] ++ rebuild (es.drop j)⟩ :: out
      -- What comes behind this one has it before itself.
      if at_ == .first then return out
    if at_ == .first && speaks s then return out
  return out

/-- The shortest way to declare the variables of a function. -/
def placed (ss : List Stmt) (at_ : Where := .anywhere) : List Stmt :=
  let directives := ss.takeWhile (· matches .directive _)
  let (vars, body) := variablesOf (ss.drop directives.length)
  if vars.isEmpty then ss else
  let pulled := body.flatMap fun s => match headOf s with
    | some (es, rebuild) => let es' := allPulled vars es; if es' == es then [s] else rebuild es'
    | none => [s]
  let best := (of vars body :: if pulled == body then [] else [of vars pulled]).foldl (init := none) fun (best : Option (Nat × List Stmt)) new =>
    if best.any (·.1 ≤ new.1) then best else some new
  directives ++ (best.map (·.2)).getD (ss.drop directives.length)
where
  /-- The shortest way for these statements, and its length. Only what is different is printed for each. -/
  of (vars : List String) (body : List Stmt) : Nat × List Stmt :=
    -- A statement with what has to be between it and the next one.
    let inside (ss : List Stmt) : Nat := sizeOfStmts (ss ++ [.expr zero]) - 1
    let sizes := (body.map fun s => inside [s]).toArray
    let last := sizeOfStmts (body.drop (body.length - 1))
    let all := sizes.sum
    let end_ := sizes.back?.getD 0
    let sizeWith (d : Declared) : Nat :=
      if d.place ≥ body.length then inside d.front + all - end_ + last
      else if d.place + 1 == body.length then inside d.front + all - end_ + sizeOfStmts d.new
      else inside d.front + all - sizes[d.place]! + inside d.new - end_ + last
    let best := (declarations vars body at_).foldl (init := none) fun (best : Option (Nat × Declared)) d =>
      let n := sizeWith d
      if best.any (·.1 ≤ n) then best else some (n, d)
    match best with
    | some (n, d) => (n, d.front ++ body.take d.place ++ d.new ++ body.drop (d.place + 1))
    | none => (all, body)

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

/-- How the variables of the script are made. -/
inductive MadeBy where
  | var
  /-- As short as `var`, and faster, since such a variable is no property of the global object. But nobody can ask for one before it's declared. -/
  | let_ (at_ : Where)
  /-- By their first assignments, but for these, which are declared. -/
  | assignments (declared : List String)
deriving BEq, Hashable, Inhabited

/-- A script with its final names as it is printed. -/
def finished (ss : Script) (templates : Bool := true) (how : MadeBy := .var) : Script :=
  let ss := (ss.map (formVisit templates).inStmt).map placeStmt
  match how with
  | .var => placed ss
  | .let_ at_ => (placed ss at_).map fun | .decl .var ds => .decl .let_ ds | s => s
  | .assignments xs =>
    -- Strict code can't do that.
    if ss.any (· matches .directive _) then placed ss else
    let (vars, body) := variablesOf ss
    placed (declaring (vars.filter xs.contains) body)

/-- The text of a simple script. -/
def textFor (lib : Liberties) (ss : Script) (how : Naming := {}) (templates : Bool := true) : Source :=
  print (finished (named (if lib.parameters then blanked ss else ss) how) templates)

end Minify.Search
