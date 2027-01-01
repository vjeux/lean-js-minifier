import Minify.Search.Simplify

/-!
# Other scripts near a script

Bold changes (spec 040 FR4): a part is left out, or one of its own parts or a constant takes its place, a function of the standard is exchanged for a shorter one, two
variables become one. Most of these change what a script does. The search throws those out with the quick evaluator, and the check decides about the rest.
-/

namespace Minify.Search

open Minify.Syntax

/-- What a change was. One that the check refused isn't tried again. -/
inductive Change where
  | part (old new : Expr)
  | statement (old : Stmt) (new : List Stmt)
  /-- A rule that is right or wrong in all places alike. -/
  | rule (name : String)
deriving BEq, Inhabited

/-- A thing, and others that can stand in its place, each with one change. -/
structure Vary (α : Type) where
  this : α
  others : List (Change × α) := []

instance : Applicative Vary where
  pure a := ⟨a, []⟩
  map f a := ⟨f a.this, a.others.map fun (c, x) => (c, f x)⟩
  seq f a := let a := a (); ⟨f.this a.this, f.others.map (fun (c, g) => (c, g a.this)) ++ a.others.map fun (c, x) => (c, f.this x)⟩

instance {α : Type} [Inhabited α] : Inhabited (Vary α) := ⟨⟨default, []⟩⟩

mutual
partial def mapVisit (f : Expr → Expr) : Visit Id where
  expr := mapExpr f
  stmt s := (mapVisit f).inStmt s
  stmts ss := ss.map (mapVisit f).inStmt
  target
    | .name x => .name x
    | e => (mapVisit f).inExpr e
partial def mapExpr (f : Expr → Expr) (e : Expr) : Expr := f ((mapVisit f).inExpr e)
end

/-- A script with every expression changed, those inside of others first. -/
def mapped (f : Expr → Expr) (ss : Script) : Script := ss.map (mapVisit f).inStmt

mutual
partial def gatherVisit {α : Type} (f : Expr → List α) : Visit (StateM (Array α)) where
  expr := gatherExpr f
  stmt s := (gatherVisit f).inStmt s
  stmts ss := ss.mapM (gatherVisit f).inStmt
  target
    | .name x => pure (.name x)
    | e => (gatherVisit f).inExpr e
partial def gatherExpr {α : Type} (f : Expr → List α) (e : Expr) : StateM (Array α) Expr := do
  modify (· ++ (f e).toArray)
  (gatherVisit f).inExpr e
end

/-- What is found in all expressions of a script. -/
def gathered {α : Type} (f : Expr → List α) (ss : Script) : Array α := ((ss.forM fun s => discard ((gatherVisit f).inStmt s)).run #[]).2

mutual
partial def readsVisit (x : String) (by_ : Nat → Option Expr) : Visit (StateM Nat) where
  expr := readsExpr x by_
  stmt s := (readsVisit x by_).inStmt s
  stmts ss := ss.mapM (readsVisit x by_).inStmt
  target
    | .name y => pure (.name y)
    | e => (readsVisit x by_).inExpr e
partial def readsExpr (x : String) (by_ : Nat → Option Expr) (e : Expr) : StateM Nat Expr := do
  match e with
  | .name y =>
    if x != y then return e
    let n ← modifyGet fun n => (n, n + 1)
    return (by_ n).getD e
  | e => (readsVisit x by_).inExpr e
end

/-- An expression with another one where a variable is read last, by the order of evaluation. -/
def atLastRead (x : String) (by_ e : Expr) : Option Expr :=
  let n := ((readsExpr x (fun _ => none) e).run 0).2
  if n == 0 then none else some ((readsExpr x (fun i => if i + 1 == n then some by_ else none) e).run 0).1

/-- A list without one of its elements, for each. -/
def without {α : Type} (as : List α) : List (List α) := (List.range as.length).map fun i => as.eraseIdx i

/-- A list with one element changed, in all given ways. -/
def changing {α : Type} (f : α → List α) (as : List α) : List (List α) :=
  as.zipIdx.flatMap fun (a, i) => (f a).map fun b => as.set i b

/-- A function without one of its parameters, for each. -/
def withoutParameter (f : Func) : List Func :=
  (List.range f.params.length).map fun i => { f with params := f.params.eraseIdx i, locals := if i ≥ f.params.length - f.locals then f.locals - 1 else f.locals }

def zero : Expr := .num 0
def one : Expr := .num 1

/-- Numbers that could stand for one. -/
def otherNumbers (x : Float) : List Expr :=
  let small := [0, 1, 2, x - 1, x + 1].filter fun y => y != x && y ≥ 0
  let signed := if x ≥ 2147483648 && x < 4294967296 then [negative (x - 4294967296)] else []
  -- A power of two, and one less.
  let powers := if x ≥ 1024 && x == x.floor && x < 1e300 then
      (let k := x.log2.round
       if Float.pow 2 k == x then [Expr.binary .exp (.num 2) (.num k)] else if Float.pow 2 (x + 1).log2.round == x + 1 then [.binary .sub (.binary .exp (.num 2) (.num (x + 1).log2.round)) one] else [])
    else []
  powers ++ signed ++ small.map negative ++ (if x == 1 then [.unary .minus one] else [])

/-- The expressions that an expression is made of. -/
def childrenOf (e : Expr) : List Expr :=
  let note : Visit (StateM (List Expr)) := { expr := fun e => do modify (e :: ·); return e, stmt := pure, stmts := pure, target := pure }
  ((note.inExpr e).run []).2.reverse

/-- Methods, each with a shorter one that often does the same. -/
def shorterMethods : List (String × List String) := [
  ("forEach", ["map"]), ("substring", ["slice"]), ("substr", ["slice"]), ("trimStart", ["trim"]), ("trimEnd", ["trim"]), ("lastIndexOf", ["indexOf"]), ("findLast", ["find"]),
  ("findIndex", ["find"]), ("replaceAll", ["replace"]), ("filter", ["map", "find"]), ("unshift", ["push"]), ("every", ["map"]), ("some", ["find", "map"]), ("concat", ["push"]),
  ("toString", ["at"]), ("entries", ["keys"]), ("reduce", ["map"]), ("charCodeAt", ["at"]), ("startsWith", ["includes"]), ("endsWith", ["includes"])]

/-- Calls of the standard that are shorter as something else. -/
def otherCalls (f : Expr) (as : List Item) : List Expr :=
  match f, as with
  | .member (.name "Math") _ (.name "floor"), [.expr a] => [.unary .bitNot (.unary .bitNot a), .binary .bitOr a zero]
  | .member (.name "Math") _ (.name "trunc"), [.expr a] => [.unary .bitNot (.unary .bitNot a), .binary .bitOr a zero]
  | .member (.name "Math") _ (.name "pow"), [.expr a, .expr b] => [.binary .exp a b]
  | .member (.name "Math") _ (.name "sqrt"), [.expr a] => [.binary .exp a (.num 0.5)]
  | .member (.name "Math") _ (.name "max"), [.expr a, .expr b] => [.cond (.binary .gt a b) a b]
  | .member (.name "Math") _ (.name "min"), [.expr a, .expr b] => [.cond (.binary .lt a b) a b]
  | .name "String", [.expr a] => [.template [[], []] [a], .binary .add a (.str [])]
  | .name "Number", [.expr a] | .name "parseInt", .expr a :: _ | .name "parseFloat", [.expr a] => [.unary .plus a]
  | .name "Boolean", [.expr a] => [.unary .not (.unary .not a)]
  | .member (.name "Array") _ (.name "from"), [.expr a] => [.array [.spread a]]
  | .member (.name "Array") _ (.name "from"), [.expr a, .expr g] => [.call (.member (.array [.spread a]) false (.name "map")) false [.expr g]]
  | .member (.name "Object") _ (.name "assign"), .expr (.object ps) :: as =>
    [.object (ps ++ as.filterMap fun | .expr e => some (.spread e) | _ => none)]
  | .member a _ (.name "slice"), [] => [.array [.spread a]]
  | .member a _ (.name "concat"), as => [.array (.spread a :: as.map fun | .expr e => .spread e | i => i), .array (.spread a :: as)]
  | .member a _ (.name "charAt"), [.expr i] => [.member a false (.computed i)]
  | .member a _ (.name "push"), [.expr x] => [.assign none (.target (.member a false (.computed (.member a false (.name "length"))))) x]
  | .member a _ (.name "hasOwnProperty"), [.expr k] => [.binary .isIn k a]
  | .member a _ (.name "join"), [.expr (.str [0x2C])] => [.call (.member a false (.name "join")) false [], .binary .add a (.str [])]
  | .member a _ (.name "has"), as => [.call (.member a false (.name "get")) false as]
  | .member a _ (.name "indexOf"), as => [.call (.member a false (.name "includes")) false as]
  | .member a _ (.name "toString"), [] => [.binary .add a (.str [])]
  | .member a _ (.name "split"), [.expr (.str [])] => [.array [.spread a]]
  | _, _ => []

def arrowOf (params : List Slot) (e : Expr) : Func := { name := none, arrow := true, async := false, generator := false, params, rest := none, body := [.return_ (some e)] }

/-- Copies of one object with changes that depend on a condition, as one copy with changes that do. -/
def factored (e : Expr) : Option Expr := do
  let rec first : Expr → Option Expr
    | .object (.spread s :: _) => some s
    | .cond _ a b => (first a).or (first b)
    | _ => none
  let s ← first e
  guard (s matches .name _)
  let rec rest : Expr → Option Expr
    | .object (.spread t :: ps) => if s == t then some (if ps.isEmpty then zero else .object ps) else none
    | .cond c a b => do return .cond c (← rest a) (← rest b)
    | e => if e == s then some zero else none
  return .object [.spread s, .spread (← rest e)]

/-- A function that takes the properties it needs out of its parameter, and one that doesn't do that. -/
def destructured (f : Func) : List Func :=
  f.params.zipIdx.flatMap fun (p, i) => match p with
    | .slot (.object ps none) none =>
      let names := ps.filterMap fun | .mk (.name k) (.target (.name x)) none => some (x, k) | _ => none
      if names.length != ps.length then [] else
      let x := "%object"
      let to (y : String) : Option Expr := (names.find? (·.1 == y)).map fun (_, k) => .member (.name x) false (.name k)
      [{ f with params := f.params.set i (.slot (.target (.name x)) none), body := f.body.map (substStmt to) }]
    | .slot (.target (.name x)) none =>
      let inside := [Stmt.func { f with params := [], name := none }]
      let uses := gathered (fun | .member (.name y) false (.name k) => if x == y then [k] else [] | _ => []) inside
      if uses.isEmpty || occursIn x f.body != uses.size then [] else
      let put : Visit Id := mapVisit fun e => match e with
        | .member (.name y) false (.name k) => if x == y then .name (x ++ "%" ++ k) else e
        | e => e
      let ps := uses.toList.eraseDups.map fun k => PatternProperty.mk (.name k) (.target (.name (x ++ "%" ++ k))) none
      [{ f with params := f.params.set i (.slot (.object ps none) none), body := f.body.map put.inStmt }]
    | _ => []

/-- What can stand for an expression. -/
def otherExprs (e : Expr) : List Expr :=
  let parts := childrenOf e
  let simple : List Expr := match e with
    | .name _ | .num _ | .null | .bool _ => []
    | _ => [zero]
  let own : List Expr := match e with
    | .num x => otherNumbers x
    | .null => [zero, .undefined]
    | .bool b => [if b then one else zero]
    | .str s => if s.isEmpty then [zero] else [.str []]
    | .name _ => [zero, one]
    | .this => [zero]
    | .template ts es => (List.range es.length).map (fun i => .template (ts.eraseIdx i) (es.eraseIdx i)) ++ (List.range es.length).map (fun i => .template (ts.eraseIdx (i + 1)) (es.eraseIdx i)) ++
        (if (ts.any fun t => !t.isEmpty) then (ts.zipIdx.filter fun p => !p.1.isEmpty).map (fun (_, i) => .template (ts.set i []) es) else [])
    | .array is => (without is).map .array ++ (match is with
        | [.spread (.call (.name "Array") _ [.expr (.num n)])] => if n ≤ 6 then [.array (List.replicate n.toUInt64.toNat (.expr zero))] else []
        | _ => [])
    | .object ps => (without ps).map .object
    | .call f opt as =>
      (match f with | .member o _ _ => [o] | _ => []) ++ (without as).map (.call f opt ·) ++ otherCalls f as ++
        (match f with
          | .member o opt' (.name m) => ((shorterMethods.find? (·.1 == m)).map fun p => p.2.map fun m' => Expr.call (.member o opt' (.name m')) opt as).getD []
          | _ => []) ++
        -- With one element there is nothing to go through.
        (match f, as with
          | .member a _ (.name _), [.expr (.func g)] => match g.params, g.body with
            | .slot (.target (.name x)) none :: _, [.return_ (some e)] => [subst (fun y => if x == y then some (.member a false (.computed zero)) else none) e]
            | _, _ => []
          | _, _ => []) ++
        -- A list of values can be given as one.
        (match as with | [.spread a] => [.call f opt [.expr a]] | _ => [])
    | .new f as => (without as).map (.new f ·) ++ [.call f false as]
    | .unary .not a => [a]
    | .unary .minus (.num x) => [.num x, .unary .minus one, zero, one]
    | .binary op a b =>
      (match op with
        | .same => [.binary .eq a b, .unary .not (.binary .sub a b), .unary .not a, .unary .not b]
        | .eq => [.unary .not (.binary .sub a b), .unary .not a, .binary .lt a b, .binary .gt a b]
        | .notSame | .ne => [.binary .sub a b, .binary .ne a b, .binary .lt a b, .binary .gt a b]
        | .le => [.binary .lt a b, .binary .sub b a]
        | .ge => [.binary .gt a b, .unary .bitNot a, .binary .sub a b]
        | .lt => [.binary .sub a b, .binary .gt b a, .binary .le a b]
        | .gt => [.binary .sub a b, .binary .lt b a, .binary .ge a b]
        | .and => [.binary .bitAnd a b, .binary .mul a b, .binary .lt a b]
        | .or => [.binary .bitOr a b, .binary .add a b, .binary .coalesce a b]
        | .coalesce => [.binary .or a b]
        -- `x+1` is `++x` where nobody asks for `x` any more.
        | .add => [.binary .sub a b] ++ (match b with | .num 1 => if a matches .name _ | .member .. then [.update true true a] else [] | _ => [])
        | .sub => [.binary .lt a b] ++ (match b with | .num 1 => if a matches .name _ | .member .. then [.update true false a] else [] | _ => [])
        | .div => [.binary .mul a b]
        | .shr => [.binary .sar a b]
        | .bitXor => (match b with | .unary .minus (.num 1) => [.unary .bitNot a] | _ => [])
        | .rem => [.binary .bitAnd a (match b with | .num x => .num (x - 1) | b => b)]
        | _ => [])
    | .cond c a b =>
      -- The next place in a circle.
      (match c, a, b with
        | .binary .lt x (.num n), .update _ true y, .assign none (.target z) (.num 0) =>
          if x == y && y == z then [Expr.assign none (.target x) (.binary .rem (.update true true x) (.num (n + 1)))] else []
        | _, _, _ => []) ++
      [.binary .and c a, .binary .or c b, .cond c b a] ++ (if b matches .num _ then [.binary .mul c a] else []) ++ (factored e).toList
    | .seq es => (without es).map seqOf ++ (List.range es.length).filterMap fun i =>
      -- `f(x),x++` is `f(x++)`, and `a,f()` is `f(a)`.
      match (es[i]? : Option Expr), (es[i + 1]? : Option Expr) with
      | some a, some (.update _ up (.name x)) => (atLastRead x (.update false up (.name x)) a).map fun a => seqOf (es.take i ++ [a] ++ es.drop (i + 2))
      | some a, some (.call f false []) => some (seqOf (es.take i ++ [.call f false [.expr a]] ++ es.drop (i + 2)))
      | _, _ => none
    | .assign op t v =>
      (match op with
        | some .add => [.assign none t v, .assign (some .sub) t v]
        | some _ => [.assign none t v]
        | none => []) ++ (match t with
        | .object ps rest => (without ps).map fun ps => .assign op (.object ps rest) v
        | .array ps rest => (without ps).map fun ps => .assign op (.array ps rest) v
        | _ => [])
    | .update p up t => [.update (!p) up t, t, .binary (if up then .add else .sub) t one]
    | .member o _ (.name "length") => [o]
    | .member o opt k => if opt then [.member o false k] else []
    | .chain e => [e]
    | .func f =>
      (withoutParameter f).map .func ++ (if f.body.isEmpty then [] else [.func { f with body := [] }]) ++
        (destructured f).map .func ++
        -- `x=>f(x)` is `f`.
        (match f.params, f.body with
          | [.slot (.target (.name x)) none], [.return_ (some (.call g false [.expr (.name y)]))] => if x == y then [g] else []
          | _, _ => [])
    | .class_ c => (without c.elements).map (fun es => .class_ { c with elements := es }) ++ (if c.extends_.isSome then [.class_ { c with extends_ := none }] else [])
    | _ => []
  let children := parts.filter fun p => p != zero
  simple ++ children ++ own

/-- A loop that puts something into a new array in each round, as a `map`. -/
def asMap (s : Stmt) : List Stmt :=
  let put (before : List Expr) (r : String) (a : Expr) (params : List Slot) (body : Expr) : Option Stmt :=
    match before.findIdx? (· == .assign none (.target (.name r)) (.array [])) with
    | some j => some (.expr (seqOf (before.eraseIdx j ++ [.assign none (.target (.name r)) (.call (.member a false (.name "map")) false [.expr (.func (arrowOf params body))])])))
    | none => none
  let pushed (b : Expr) : Option (String × Expr) := match splitLast (partsOf b) with
    | (bs, .call (.member (.name r) _ (.name "push")) _ [.expr e]) => some (r, seqOf (bs ++ [e]))
    | _ => none
  match s with
  | .forOf false (.assign p) e (.expr b) =>
    let (before, a) := splitLast (partsOf e)
    match pushed b with
    | some (r, e) => (put before r a [.slot p none] e).toList ++ (put before r (.array [.spread a]) [.slot p none] e).toList
    | none => []
  | .forIn (.assign p) e (.expr b) =>
    let (before, a) := splitLast (partsOf e)
    match pushed b with
    | some (r, e) => (put before r (.call (.member (.name "Object") false (.name "keys")) false [.expr a]) [.slot p none] e).toList
    | none => []
  | .for_ (some (.expr e)) (some (.binary .lt (.name i) n)) step (.expr b) =>
    let isCounting := (partsOf e).contains (.assign none (.target (.name i)) zero)
    let isStep := match step with | some (.update _ true (.name j)) => i == j | none => true | _ => false
    if !isCounting || !isStep then [] else
    let before := (partsOf e).filter (· != .assign none (.target (.name i)) zero)
    -- Where the step is inside of the body, it goes.
    let b := if step.isSome then b else mapExpr (fun | .update false true (.name j) => if i == j then .name i else .update false true (.name j) | e => e) b
    let param (x : String) : Slot := .slot (.target (.name x)) none
    let element (a e : Expr) : Expr := mapExpr (fun f => if f == .member a false (.computed (.name i)) then .name "%element" else f) e
    let ways (r : Option String) (e : Expr) : List Stmt :=
      let make (a : Expr) (ps : List Slot) (e : Expr) : Option Stmt := match r with
        | some r => put before r a ps e
        | none => some (.expr (seqOf (before ++ [.call (.member a false (.name "map")) false [.expr (.func (arrowOf ps e))]])))
      -- The arrays whose elements are looked at.
      let arrays := (match n with | .member a false (.name "length") => [a] | _ => []) ++
        (gathered (fun | .member a false (.computed (.name j)) => if i == j then [a] else [] | _ => []) [.expr e]).toList
      (arrays.eraseDups.flatMap fun a => (make a [param "%element"] (element a e)).toList ++ (make a [param "%element", param i] (element a e)).toList) ++ (make (.array [.spread (.call (.name "Array") false [.expr n])]) [param "%element", param i] e).toList
    match pushed b with
    | some (r, e) => ways (some r) e ++ ways none b
    | none => ways none b
  | _ => []

/-- What can stand for a statement, as lists of statements. -/
def otherStmts (s : Stmt) : List (List Stmt) :=
  (asMap s).map (fun s => [s]) ++ [[]] ++ match s with
  | .if_ c a b =>
    [[a]] ++ (b.map fun b => [b]).toList ++ [[.expr c]] ++ (if b.isSome then [[.if_ c a none]] else [])
  | .for_ start test step body =>
    -- A text that gets longer until it is long enough.
    (match start, test, step, body with
      | start, some (.binary .lt (.member (.name x) _ (.name "length")) n), none, .expr (.assign none (.target (.name y)) (.binary .add a (.name z))) =>
        if x == y && x == z then [start.toList ++ [.expr (.assign none (.target (.name x)) (.call (.member (.name x) false (.name "padStart")) false [.expr n, .expr a]))]] else []
      | start, some (.binary .lt (.member (.name x) _ (.name "length")) n), none, .expr (.assign (some .add) (.target (.name y)) a) =>
        if x == y then [start.toList ++ [.expr (.assign none (.target (.name x)) (.call (.member (.name x) false (.name "padEnd")) false [.expr n, .expr a]))]] else []
      | _, _, _, _ => []) ++
    [start.toList ++ [body]] ++ (if step.isSome then [[.for_ start test none body]] else []) ++ (if test.isSome then [[.for_ start none step body]] else []) ++
      (if start.isSome then [[.for_ none test step body]] else []) ++
      -- The step at the last use of what it changes.
      (match step, body with
        | some (.update _ up (.name x)), .expr e => ((atLastRead x (.update false up (.name x)) e).map fun e => [Stmt.for_ start test none (.expr e)]).toList
        | _, _ => []) ++
      -- Through the elements instead of their places.
      (match start, test, step with
        | some (.expr (.assign none (.target (.name i)) (.num 0))), some (.binary .lt (.name i') (.member a false (.name "length"))), some (.update _ true (.name i'')) =>
          if i == i' && i == i'' then
            let inside : Visit Id := mapVisit fun e => if e == .member a false (.computed (.name i)) then .name i else e
            [[.forOf false (.assign (.target (.name i))) a (inside.inStmt body)]]
          else []
        | _, _, _ => []) ++
      (match step, start with
        | some (.update _ up (.name x)), some (.expr (.assign none (.target (.name y)) v)) =>
          if x == y && up then
            -- The other way round, from the end to zero.
            (match test with
              | some (.binary .lt (.name z) n) => if z == x then [[.for_ (some (.expr (.assign none (.target (.name x)) n))) (some (.update false false (.name x))) none body]] else []
              | _ => [])
          else if x == y && !up then
            (match v with
              | .binary .sub v' (.num 1) => [[.for_ (some (.expr (.assign none (.target (.name x)) v'))) (some (.update false false (.name x))) none body]]
              | _ => [])
          else []
        | _, _ => [])
  | .forOf false (.assign p) a (.expr e) => [[.expr e], [.expr (.call (.member a false (.name "map")) false [.expr (.func (arrowOf [.slot p none] e))])]]
  | .forIn _ _ body | .forOf _ _ _ body | .while_ _ body | .doWhile body _ | .labelled _ body => [[body]]
  | .block ss => [ss]
  | .return_ (some e) => [[.return_ none], [.expr e]]
  | .throw e => [[.expr e]]
  | .try_ b h f => [b, b ++ f.getD []] ++ (h.map fun h => h.body).toList ++ (h.map fun h => [Stmt.try_ b (some { h with body := [] }) f]).toList ++
      (if f.isSome && h.isSome then [[.try_ b h none]] else []) ++ (h.bind fun h => h.param.map fun _ => [Stmt.try_ b (some { h with param := none }) f]).toList
  | .switch e cs => (without cs).map (fun cs => [.switch e cs]) ++ cs.map (·.body.filter fun | .break_ none => false | _ => true)
  | .class_ c => (without c.elements).map fun es => [.class_ { c with elements := es }]
  | .func f => (withoutParameter f).map fun f => [.func f]
  | .decl kind ds => (without ds).map fun ds => if ds.isEmpty then [] else [.decl kind ds]
  | _ => []

/-- What the step from an expression to another one is. Other operators and other functions are rules, and the rest is for one place. -/
def changeOf (e x : Expr) : Change :=
  if x == zero || (childrenOf e).contains x then .part e x else
  match e, x with
  | .binary op .., _ => .rule ("operator " ++ Print.binaryText op)
  | .call (.member _ _ (.name m)) _ _, .call (.member _ _ (.name m')) _ _ => if m == m' then .part e x else .rule s!"{m} as {m'}"
  | .call (.member _ _ (.name m)) .., _ => .rule m
  | _, _ => .part e x

mutual
partial def varyVisit (_ : Unit) : Visit Vary where
  expr := varyExpr
  stmt s := ⟨s, (varyStmt s).map fun (c, ss) => (c, match ss with | [s] => s | ss => .block ss)⟩
  stmts := varyStmts
  target
    | .name x => ⟨.name x, []⟩
    | e => (varyVisit ()).inExpr e

/-- An expression with one change in it, in all ways. -/
partial def varyExpr (e : Expr) : Vary Expr := ⟨e, (otherExprs e).map (fun x => (changeOf e x, x)) ++ ((varyVisit ()).inExpr e).others⟩

partial def varyStmt (s : Stmt) : List (Change × List Stmt) :=
  (otherStmts s).map (fun new => (.statement s new, new)) ++ ((varyVisit ()).inStmt s).others.map fun (c, s) => (c, [s])

partial def varyStmts (ss : List Stmt) : Vary (List Stmt) :=
  ⟨ss, ss.zipIdx.flatMap fun (s, i) => (varyStmt s).map fun (c, new) => (c, ss.take i ++ new ++ ss.drop (i + 1))⟩
end

/-! ## Changes in more than one place -/

/-! ## Parts by their numbers -/

mutual
partial def numberedVisit (f : Nat → Expr → Expr) : Visit (StateM (Array Expr)) where
  expr := numberedExpr f
  stmt s := (numberedVisit f).inStmt s
  stmts ss := ss.mapM (numberedVisit f).inStmt
  target
    | .name x => pure (.name x)
    | e => (numberedVisit f).inExpr e
/-- Changes the expressions of a script with a function that gets their numbers. Those whose value isn't all that counts are left out. -/
partial def numberedExpr (f : Nat → Expr → Expr) (e : Expr) : StateM (Array Expr) Expr := do
  match e with
  | .num _ | .str _ | .bool _ | .null | .big _ | .regex _ | .super | .«import» | .chain _ | .unary .delete _ | .unary .typeof _ | .unary .void (.num _) => return e
  | .func _ | .class_ _ | .object _ | .array _ => (numberedVisit f).inExpr e
  | e =>
    let n ← modifyGet fun es => (es.size, es.push e)
    let e ← match e with
      | .call (.member .super opt k) opt' as => pure (.call (.member .super opt k) opt' as)
      | .call (.member o opt k) opt' as =>
        return f n (.call (.member (← numberedExpr f o) opt (← (numberedVisit f).key k)) opt' (← each (numberedVisit f).item as))
      | .tagged .. => pure e
      | e => (numberedVisit f).inExpr e
    return f n e
end

/-- The changed script, and the expressions by their numbers. -/
def numbered (f : Nat → Expr → Expr) (ss : Script) : Script × Array Expr := (ss.mapM (numberedVisit f).inStmt).run #[]

/-- A script that tells what its parts are. -/
def probed (ss : Script) : Script × Array Expr := numbered (fun n e => .call (.name "%probe") false [.expr (.num n.toFloat), .expr e]) ss

/-- The variables that get a value once, each with that value. -/
def constantsIn (c : Ctx) (ss : Script) : List (String × Expr) :=
  ((ss.forM settingStmt).run #[]).2.toList.filter fun (x, _) => c.usage.isConst x && c.usage.writesOf x == 1

/-- The values that a variable gets. -/
def settingsOf (x : String) (ss : Script) : List Expr := (((ss.forM settingStmt).run #[]).2.toList.filter (·.1 == x)).map (·.2)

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

/-- The names that each scope binds. -/
def groupsOf (scopes : Scopes) : List (List String) := Id.run do
  let mut m : Std.HashMap Nat (List String) := {}
  for x in scopes.order do
    if let some v := scopes.variables[x]? then m := m.insert v.scope (m.getD v.scope [] ++ [x])
  return m.toList.map (·.2)

def isConstant (v : Expr) : Bool := match v with
  | .num _ | .bool _ | .str _ | .null | .unary .minus (.num _) | .unary .not (.num _) => true
  | v => isUndefined v

/-- Other values that a variable could start with. -/
def otherStarts (v : Expr) : List Expr := match v with
  | .num x => [negative (x - 1), negative (x + 1), zero, one, .num 2, .unary .minus one].filter (· != v)
  | .bool b => [if b then zero else one]
  | .unary .not (.num x) => [if x == 0 then zero else one]
  | _ => [zero, one]

/-- A function that ends with a call of another one becomes that one, which does first what the function did before the call, or does it last. Then the first call of the
other one starts one step too early, so other first values of the variables are tried. -/
def rotations (c : Ctx) (ss : Script) : List Script :=
  let fs := (constantsIn c ss).filterMap fun (x, v) => match v with | .func f => some (x, f) | _ => none
  (gathered (fun | .func g => [g] | _ => []) ss).toList.flatMap fun g =>
    let (before, last) := match g.body with
      | [.return_ (some e)] | [.expr e] => splitLast (partsOf e)
      | _ => ([], zero)
    match last with
    | .call (.name f) false [] =>
      if before.isEmpty then [] else
      match fs.find? (·.1 == f) with
      | none => []
      | some (_, h) =>
        if h == g then [] else
        let own := match h.body with
          | [.return_ (some b)] | [.expr b] => some (partsOf b)
          | _ => none
        match own with
        | none => []
        | some own =>
          let put (es : List Expr) : Script := mapped (fun e => match e with
            | .func g' => if g' == g then .name f else e
            | .assign none (.target (.name f')) (.func _) => if f' == f then .assign none (.target (.name f)) (.func { h with body := [.return_ (some (seqOf es))] }) else e
            | e => e) ss
          let first := put (before ++ own)
          let written := (before.flatMap fun e => (effectOf e).writes).eraseDups
          let starts := written.filterMap fun x => ((settingsOf x ss).find? isConstant).map fun v => (x, v)
          let withStarts := starts.foldl (fun (all : List Script) (x, v) => all ++ all.flatMap fun ss => (otherStarts v).map fun w =>
            mapped (fun e => if e == .assign none (.target (.name x)) v then .assign none (.target (.name x)) w else e) ss) [first]
          put (own ++ before) :: withStarts
    | _ => []

/-- A function without one of its parameters, and its calls without that argument. Where every call gives the same, the function knows it. -/
def parameterless (c : Ctx) (ss : Script) : List Script :=
  (constantsIn c ss).flatMap fun (x, v) => match v with
    | .func f =>
      if c.called[x]?.isNone then [] else
      (List.range f.params.length).flatMap fun i =>
        let given := (gathered (fun | .call (.name g) _ as => if g == x then [as[i]?] else [] | _ => []) ss).toList
        let p := match f.params[i]? with | some (.slot (.target (.name p)) _) => p | _ => ""
        let others := given.filter fun | some (.expr (.name q)) => q != p | _ => true
        let known := match others with
          | some (.expr a) :: rest => if rest.all (· == some (.expr a)) && isTimeless c.usage a then some a else none
          | _ => none
        let body := match known with
          | some a => f.body.map (substStmt fun y => if y == p then some a else none)
          | none => if occursIn p f.body > 0 then .decl .var [.slot (.target (.name p)) none] :: f.body else f.body
        [mapped (fun e => match e with
          | .call (.name g) opt as => if g == x then .call (.name g) opt (as.eraseIdx i) else e
          | .assign none (.target (.name g)) (.func h) => if g == x then .assign none (.target (.name g)) (.func { h with params := h.params.eraseIdx i, body, locals := if i ≥ h.params.length - h.locals then h.locals - 1 else h.locals }) else e
          | e => e) ss]
    | _ => []

/-- A variable with its value in every place where it is read. -/
def spread (c : Ctx) (ss : Script) : List Script :=
  (constantsIn c ss).filterMap fun (x, v) =>
    let n := c.usage.readsOf x
    if n == 0 || occurs x v > 0 || n * lengthOf v > 400 then none
    else some (mapped (fun e => match e with
      | .name y => if y == x then v else e
      | e => e) ss)

/-- Two variables of one function as one. -/
def mergedVariables (ss : Script) (scopes : Scopes) : List Script :=
  (groupsOf scopes).flatMap fun xs => xs.flatMap fun x => xs.filterMap fun y => if x == y then none else some (ss.map (mergeStmt x y))

/-- What stands more than once, as a variable. -/
def shared (c : Ctx) (ss : Script) : List Script :=
  let key (e : Expr) : String := Source.toText (Minify.Syntax.print [.expr e])
  let isGood (e : Expr) : Bool := match e with
    | .str s => s.length ≥ 3
    | .name x => c.usage.writesOf x == 0 && x.length ≥ 4 && x != "arguments" && x != "undefined"
    | .member (.name x) false (.name y) => c.usage.writesOf x == 0 && y.length + x.length ≥ 5
    | .call (.member (.name x) false (.name _)) false as => c.usage.writesOf x == 0 && as.all fun | .expr (.str _) | .expr (.num _) => true | _ => false
    | _ => false
  let found := gathered (fun e => if isGood e then [e] else []) ss
  let counts := found.foldl (fun (m : Std.HashMap String (Nat × Expr)) e => let k := key e; m.insert k ((m.getD k (0, e)).1 + 1, e)) {}
  let whole := counts.toList.filterMap fun (k, n, e) => if n ≥ 2 && (n - 1) * k.length > n + 5 then some e else none
  let add (e : Expr) (ss : Script) : Script := .expr (.assign none (.target (.name "%shared")) e) :: .decl .var [.slot (.target (.name "%shared")) none] :: ss
  -- The name of a property that stands often.
  let names := (gathered (fun | .member _ _ (.name x) => [x] | _ => []) ss).foldl (fun (m : Std.HashMap String Nat) x => m.insert x (m.getD x 0 + 1)) {}
  let long := names.toList.filterMap fun (x, n) => if n ≥ 3 && n * x.length > 3 * n + x.length + 4 then some x else none
  whole.map (fun e => add e (mapped (fun f => if f == e then .name "%shared" else f) ss)) ++
    long.map fun x => add (.text x) (mapped (fun | .member o opt (.name y) => if y == x then .member o opt (.computed (.name "%shared")) else .member o opt (.name y) | e => e) ss)

/-- What is done more than once, as a function. -/
def outlined (ss : Script) : List Script :=
  let key (e : Expr) : String := Source.toText (Minify.Syntax.print [.expr e])
  let found := gathered (fun e => match e with
    | .assign .. | .call .. | .template .. | .binary .. | .cond .. | .object _ | .array _ | .new .. => let k := key e; if k.length ≥ 10 then [(k, e)] else []
    | _ => []) ss
  let counts := found.foldl (fun (m : Std.HashMap String (Nat × Expr)) (k, e) => m.insert k ((m.getD k (0, e)).1 + 1, e)) {}
  let whole := counts.toList.filterMap fun (k, n, e) => if n ≥ 2 then some (k, e) else none
  (whole.mergeSort fun a b => a.1.length ≥ b.1.length).map fun (_, e) =>
    let f : Func := { name := none, arrow := true, async := false, generator := false, params := [], rest := none, body := [.return_ (some e)] }
    .decl .var [.slot (.target (.name "%done")) none] :: .expr (.assign none (.target (.name "%done")) (.func f)) ::
      mapped (fun g => if g == e then .call (.name "%done") false [] else g) ss

/-- A call of a function that needs nothing, in the place of another call. -/
def rerouted (c : Ctx) (ss : Script) : List Script :=
  let fs := (constantsIn c ss).filterMap fun (x, v) => match v with | .func f => if f.params.length ≤ f.locals then some x else none | _ => none
  if fs.isEmpty then [] else
  let calls := (gathered (fun | .call f o as => [Expr.call f o as] | _ => []) ss).toList.eraseDups
  calls.flatMap fun e => fs.filterMap fun f => let g := Expr.call (.name f) false []; if e == g then none else some (mapped (fun h => if h == e then g else h) ss)

/-- A variable in the place of something that could have its value. -/
def reused (scopes : Scopes) (ss : Script) : List Script :=
  let parts := (gathered (fun e => match e with
    | .member .. | .call .. | .binary .. | .cond .. | .assign .. => if (Minify.Syntax.print [.expr e]).length ≤ 60 then [e] else []
    | _ => []) ss).toList.eraseDups
  let names := scopes.order.toList
  if parts.length * names.length > 2000 then [] else
  parts.flatMap fun e => names.map fun x => mapped (fun f => if f == e then .name x else f) ss

/-- An object that only its properties are asked of, as variables. -/
def dissolved (c : Ctx) (ss : Script) : List Script :=
  (constantsIn c ss).filterMap fun (x, v) => match v with
    | .object ps =>
      let fields := ps.filterMap fun
        | .value (.name k) e => some (k, e)
        | .method (.name k) .method f => if usesOwn f || f.generator then none else some (k, .func { f with arrow := true })
        | _ => none
      let uses := (gathered (fun | .member (.name y) false (.name _) => if y == x then [()] else [] | _ => []) ss).size
      if fields.length != ps.length || uses < c.usage.readsOf x then none
      else
        let name (k : String) : String := x ++ "%" ++ k
        let set (k : String) (e : Expr) : Expr := .assign none (.target (.name (name k))) e
        some (.decl .var (fields.map fun (k, _) => .slot (.target (.name (name k))) none) :: mapped (fun e => match e with
          | .member (.name y) false (.name k) => if y == x then .name (name k) else e
          | .assign op (.target (.member (.name y) false (.name k))) v => if y == x then .assign op (.target (.name (name k))) v else e
          | .update p up (.member (.name y) false (.name k)) => if y == x then .update p up (.name (name k)) else e
          | .assign none (.target (.name y)) (.object _) => if y == x then seqOf (fields.map fun (k, e) => set k e) else e
          | e => e) ss)
    | _ => none

/-- Objects with one property as what is in it. -/
def unwrapped (ss : Script) : List Script :=
  let objects := gathered (fun | .object ps => [ps] | _ => []) ss
  let keys := (objects.toList.flatMap fun ps => ps.filterMap fun | .value (.name k) _ => some k | _ => none).eraseDups
  keys.filterMap fun k =>
    let isAlone := objects.all fun ps => match ps with
      | [.value (.name _) _] => true
      | ps => !ps.any fun | .value (.name k') _ => k == k' | .spread _ => true | _ => false
    if !isAlone then none
    else some (mapped (fun e => match e with
      | .object [.value (.name k') v] => if k == k' then v else e
      | .member o _ (.name k') => if k == k' then o else e
      | e => e) ss)

/-- An expression that becomes a call of a function of the script: one of its parts is given to it, together with the rest. -/
def recalled (c : Ctx) (ss : Script) : List Script :=
  let fs := (constantsIn c ss).filterMap fun (x, v) => match v with | .func f => if f.params.length ≥ 2 then some x else none | _ => none
  if fs.isEmpty then [] else
  let places := (gathered (fun | .object ps => if ps.length ≥ 2 then [ps] else [] | _ => []) ss).toList.eraseDups
  places.flatMap fun ps => (List.range ps.length).flatMap fun i => match (ps[i]? : Option Property) with
    | some (.value _ v) => fs.flatMap fun f =>
      let rest := Expr.object (ps.eraseIdx i)
      [[rest, v], [v, rest]].map fun as => mapped (fun e => if e == .object ps then .call (.name f) false (as.map .expr) else e) ss
    | _ => []

mutual
/-- *this* as a variable, in a function that becomes one without it. -/
partial def selfVisit (x : String) : Visit Id where
  expr := selfExpr x
  stmt s := match s with
    | .func _ | .class_ _ => s
    | s => (selfVisit x).inStmt s
  stmts ss := ss.map fun s => match s with
    | .func _ | .class_ _ => s
    | s => (selfVisit x).inStmt s
  target := selfExpr x
partial def selfExpr (x : String) (e : Expr) : Expr :=
  match e with
  | .this => .name x
  | .func f => if f.arrow then (selfVisit x).inExpr e else e
  | .class_ _ => e
  | .object ps => .object <| ps.map fun
    | .value k e => .value ((selfVisit x).key k) (selfExpr x e)
    | .spread e => .spread (selfExpr x e)
    | p => p
  | e => (selfVisit x).inExpr e
end

/-- Declares variables in front of a script, and gives them values there. -/
def withVariables (vs : List (String × Option Expr)) (ss : Script) : Script :=
  .decl .var (vs.map fun (x, _) => .slot (.target (.name x)) none) :: (vs.filterMap fun (x, v) => v.map fun v => Stmt.expr (.assign none (.target (.name x)) v)) ++ ss

/-- The names of properties that are read or written by name, and how often. -/
def memberNames (ss : Script) : List (String × Nat) :=
  ((gathered (fun | .member _ _ (.name k) => [k] | _ => []) ss).foldl (fun (m : Std.HashMap String Nat) k => m.insert k (m.getD k 0 + 1)) {}).toList

/-- A property that only one object has is a variable. -/
def propertiesAsVariables (ss : Script) : List Script :=
  let written := (gathered (fun | .assign _ (.target (.member _ _ (.name k))) _ | .update _ _ (.member _ _ (.name k)) => [k] | _ => []) ss).toList.eraseDups
  let made := (gathered (fun | .object ps => ps.filterMap (fun | .value (.name k) _ => some k | _ => none) | _ => []) ss).toList.eraseDups
  (written ++ made).eraseDups.map fun k =>
    let x := "%" ++ k
    withVariables [(x, none)] <| mapped (fun e => match e with
      | .member _ _ (.name k') => if k == k' then .name x else e
      | .assign op (.target (.member _ _ (.name k'))) v => if k == k' then .assign op (.target (.name x)) v else e
      | .update p up (.member _ _ (.name k')) => if k == k' then .update p up (.name x) else e
      | .object ps => match ps.findSome? fun | .value (.name k') v => if k == k' then some v else none | _ => none with
        | some v => .seq [.assign none (.target (.name x)) v, .object (ps.filter fun | .value (.name k') _ => k != k' | _ => true)]
        | none => e
      | e => e) ss

/-- The functions of an object or a class that have names, each with what the script is without it. -/
def methodsOf (e : Expr) : List (String × Func) := match e with
  | .object ps => ps.filterMap fun
    | .method (.name k) .method f => some (k, f)
    | .value (.name k) (.func f) => some (k, f)
    | _ => none
  | .class_ c => c.elements.filterMap fun
    | .method _ (.name k) .method f => if k == "constructor" then none else some (k, f)
    | _ => none
  | .assign none (.target (.member (.member _ _ (.name "prototype")) _ (.name k))) (.func f) => [(k, f)]
  | .assign none (.target (.member _ _ (.name k))) (.func f) => [(k, f)]
  | _ => []

mutual
/-- Classes that are statements, as expressions. -/
partial def classesVisit (f : Class → Class) : Visit Id where
  expr := classesExpr f
  stmt := classesStmt f
  stmts ss := ss.map (classesStmt f)
  target := classesExpr f
partial def classesExpr (f : Class → Class) (e : Expr) : Expr := match (classesVisit f).inExpr e with
  | .class_ c => .class_ (f c)
  | e => e
partial def classesStmt (f : Class → Class) (s : Stmt) : Stmt := match (classesVisit f).inStmt s with
  | .class_ c => .class_ (f c)
  | s => s
end

/-- The classes of a script that are statements. -/
def classesIn (ss : Script) : List Class := ss.filterMap fun | .class_ c => some c | _ => none

/-- A method that only one class or object has, as a function that gets its *this* as an argument when it needs one. -/
def methodsAsFunctions (ss : Script) : List Script :=
  let all := (gathered methodsOf ss).toList ++ (classesIn ss).flatMap fun c => methodsOf (.class_ c)
  let names := memberNames ss
  all.filterMap fun (k, f) =>
    let calls := (gathered (fun | .call (.member _ _ (.name k')) _ _ => if k == k' then [()] else [] | _ => []) ss).size
    let definitions := (all.filter (·.1 == k)).length
    let assigned := (gathered (fun | .assign none (.target (.member _ _ (.name k'))) _ => if k == k' then [()] else [] | _ => []) ss).size
    if definitions != 1 || calls == 0 || ((names.find? (·.1 == k)).map (·.2)).getD 0 > calls || f.generator || f.async then none else
    let needsThis := usesOwn f
    let x := "%" ++ k
    let self := "%self"
    let g : Func := if needsThis then { (selfVisit self).func f with params := .slot (.target (.name self)) none :: f.params, arrow := true, name := none } else { f with arrow := true, name := none }
    let isLeft (k' : String) : Bool := k' != k
    let ss := mapped (fun e => match e with
      | .call (.member o _ (.name k')) opt as => if k == k' then .call (.name x) opt (if needsThis then .expr o :: as else as) else e
      | .object ps => .object (ps.filter fun | .method (.name k') _ _ | .value (.name k') (.func _) => isLeft k' | _ => true)
      | .assign none (.target (.member _ _ (.name k'))) (.func _) => if assigned > 0 && k == k' then zero else e
      | e => e) ss
    let ss := ss.map (classesStmt fun c => { c with elements := c.elements.filter fun | .method _ (.name k') .method _ => isLeft k' | _ => true })
    some (withVariables [(x, some (.func g))] ss)

/-- A getter that only one class or object has, as a function. -/
def gettersAsFunctions (ss : Script) : List Script :=
  let of (e : Expr) : List (String × Func) := match e with
    | .object ps => ps.filterMap fun | .method (.name k) .get f => some (k, f) | _ => none
    | .class_ c => c.elements.filterMap fun | .method _ (.name k) .get f => some (k, f) | _ => none
    | _ => []
  let all := (gathered of ss).toList ++ (classesIn ss).flatMap fun c => of (.class_ c)
  all.filterMap fun (k, f) =>
    if (all.filter (·.1 == k)).length != 1 then none else
    let needsThis := usesOwn f
    let x := "%" ++ k
    let self := "%self"
    let g : Func := if needsThis then { (selfVisit self).func f with params := [.slot (.target (.name self)) none], arrow := true, name := none } else { f with arrow := true, name := none }
    let isLeft (k' : String) : Bool := k' != k
    let ss := mapped (fun e => match e with
      | .member o _ (.name k') => if k == k' then .call (.name x) false (if needsThis then [.expr o] else []) else e
      | .object ps => .object (ps.filter fun | .method (.name k') .get _ => isLeft k' | _ => true)
      | e => e) ss
    let ss := ss.map (classesStmt fun c => { c with elements := c.elements.filter fun | .method _ (.name k') .get _ => isLeft k' | _ => true })
    some (withVariables [(x, some (.func g))] ss)

/-- An array of which only some elements are asked by their numbers, as variables. -/
def arraysAsVariables (c : Ctx) (ss : Script) : List Script :=
  (constantsIn c ss).filterMap fun (x, v) => match v with
    | .array is =>
      let values := is.filterMap fun | .expr e => some e | _ => none
      let places := gathered (fun
        | .member (.name y) false (.computed (.num n)) | .assign _ (.target (.member (.name y) false (.computed (.num n)))) _ | .update _ _ (.member (.name y) false (.computed (.num n))) =>
          if x == y then [n] else []
        | _ => []) ss

      if values.length != is.length || places.size < c.usage.readsOf x then none else
      let name (n : Float) : String := x ++ "%" ++ numberName n
      let all := (places.toList.map name ++ (List.range is.length).map fun i => name i.toFloat).eraseDups
      some (.decl .var (all.map fun x => .slot (.target (.name x)) none) :: mapped (fun e => match e with
        | .member (.name y) false (.computed (.num n)) => if x == y then .name (name n) else e
        | .assign op (.target (.member (.name y) false (.computed (.num n)))) v => if x == y then .assign op (.target (.name (name n))) v else e
        | .update p up (.member (.name y) false (.computed (.num n))) => if x == y then .update p up (.name (name n)) else e
        | .assign none (.target (.name y)) (.array _) => if x == y then seqOf ((values.zipIdx.map fun (v, i) => .assign none (.target (.name (name i.toFloat))) v) ++ [zero]) else e
        | e => e) ss)
    | _ => none

/-- What a function that is called with `new` gives its object, when it does nothing else. -/
def madeBy (f : Func) : Option Expr := do
  guard (f.rest.isNone && !f.arrow && !f.generator && !f.async)
  let es ← match f.body with
    | [] => some []
    | [.expr e] | [.return_ (some e)] => some (partsOf e)
    | _ => none
  let isFree (e : Expr) : Bool := !usesOwn { f with arrow := true, params := [], body := [.expr e] }
  let (sets, others) := es.partition fun | .assign none (.target (.member .this _ (.name _))) _ => true | _ => false
  guard (others.all isFree)
  let ps ← sets.mapM fun
    | .assign none (.target (.member .this _ (.name k))) v => if isFree v then some (Property.value (.name k) v) else none
    | _ => none
  return seqOf (others ++ [.object ps])

/-- Objects that are made with `new` from a class or a function that only fills them, as objects. -/
def constructorsAsFunctions (ss : Script) : List Script :=
  let make (x : String) (f : Func) (remove : Stmt → Bool) : Option Script := do
    let o ← madeBy f
    let others := (gathered (fun | .name y => if x == y then [()] else [] | _ => []) ss).size
    let uses := (gathered (fun | .new (.name y) _ => if x == y then [()] else [] | _ => []) ss).size
    guard (others == uses && uses > 0)
    let g : Func := { f with arrow := true, name := none, body := [.return_ (some o)] }
    return withVariables [("%" ++ x, some (.func g))] (mapped (fun | .new (.name y) as => if x == y then .call (.name ("%" ++ x)) false as else .new (.name y) as | e => e) (ss.filter fun s => !remove s))
  ss.filterMap fun s => match s with
    | .class_ c =>
      match c.name, c.extends_, c.elements with
      | some x, none, [.method false (.name "constructor") .method f] => make x f fun | .class_ c => c.name == some x | _ => false
      | some x, none, [] => make x { name := none, arrow := false, async := false, generator := false, params := [], rest := none, body := [] } fun | .class_ c => c.name == some x | _ => false
      | _, _, _ => none
    | .func f => f.name.bind fun x => make x f fun | .func f => f.name == some x | _ => false
    | _ => none

/-- A script with one change, and what that is. -/
abbrev Variant := Change × Script

/-- The results of a rule, each with its name and its number. -/
def byRule (name : String) (out : List Script) : List Variant := out.zipIdx.map fun (ss, i) => (.rule s!"{name} {i}", ss)

/-- All changes that touch more than one place. -/
def wideVariants (c : Ctx) (scopes : Scopes) (ss : Script) : List Variant :=
  byRule "rotation" (rotations c ss) ++ byRule "outline" (outlined ss) ++ byRule "reroute" (rerouted c ss) ++ byRule "constructor" (constructorsAsFunctions ss) ++
    byRule "method" (methodsAsFunctions ss) ++ byRule "getter" (gettersAsFunctions ss) ++ byRule "array" (arraysAsVariables c ss) ++
    byRule "property" (propertiesAsVariables ss) ++ byRule "parameter" (parameterless c ss) ++ byRule "spread" (spread c ss) ++ byRule "dissolve" (dissolved c ss) ++
    byRule "unwrap" (unwrapped ss) ++ byRule "share" (shared c ss) ++ byRule "merge" (mergedVariables ss scopes) ++ byRule "recall" (recalled c ss)

/-- Changes that are wrong nearly always. -/
def lateVariants (scopes : Scopes) (ss : Script) : List Variant := byRule "reuse" (reused scopes ss)

/-- All changes in one place. -/
def narrowVariants (ss : Script) : List Variant := (varyStmts ss).others

end Minify.Search
