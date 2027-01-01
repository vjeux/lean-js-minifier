import Minify.Search.Simplify

/-!
# Other scripts near a script

Bold changes (spec 040 FR4): a part is left out, or one of its own parts or a constant takes its place, a function of the standard is exchanged for a shorter one, two
variables become one. Most of these change what a script does. The search throws those out with the quick evaluator, and the check decides about the rest.
-/

namespace Minify.Search

open Facts.Syntax
open Facts (Source)

/-- What a change was. One that the check refused isn't tried again. -/
inductive Change where
  | part (old new : Expr)
  | statement (old : Stmt) (new : List Stmt)
  /-- A rule that is right or wrong in all places alike. -/
  | rule (name : String)
deriving BEq, Inhabited

/-- A script that is made when somebody looks at it. There are thousands of variants, and each of them is thrown away at once. -/
abbrev Made := Unit → Script

/-- A script with one change, and what that is. -/
abbrev Variant := Change × Made

/-- A part of a tree that something else can stand for. -/
inductive Part where
  | expr (e : Expr)
  | stmt (s : Stmt)
  | stmts (ss : List Stmt)
  /-- What is assigned or bound. -/
  | target (e : Expr)
deriving Inhabited

/-- A thing with its parts, one level deep, and what it is when something else stands for one of them. -/
structure Holes (α : Type) where
  this : α
  parts : List (Part × (Part → α)) := []

instance : Applicative Holes where
  pure a := ⟨a, []⟩
  map f a := ⟨f a.this, a.parts.map fun (p, put) => (p, fun x => f (put x))⟩
  seq f a := let a := a (); ⟨f.this a.this, f.parts.map (fun (p, put) => (p, fun x => put x a.this)) ++ a.parts.map fun (p, put) => (p, fun x => f.this (put x))⟩

def holes : Visit Holes where
  expr e := ⟨e, [(.expr e, fun | .expr x => x | _ => e)]⟩
  stmt s := ⟨s, [(.stmt s, fun | .stmt x => x | _ => s)]⟩
  stmts ss := ⟨ss, [(.stmts ss, fun | .stmts xs => xs | _ => ss)]⟩
  target e := ⟨e, [(.target e, fun | .target x => x | _ => e)]⟩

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
  (without f.params).map fun params => { f with params }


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
  | .member a _ (.name "fill"), _ => [.array [.spread a]]
  | .member f _ (.name "apply"), [_, .expr (.array is)] => [.call f false is]
  | .member f _ (.name "apply"), [_, .expr a] => [.call f false [.spread a]]
  | .member f _ (.name "call"), _ :: as => [.call f false as]
  | .member f _ (.name "bind"), [_] => [f]
  | .member (.call (.func f) false as) false (.name "then"), [.expr (.func g)] =>
    -- What is done with the result of an async function can be done at its end.
    match f.async, f.body.reverse, g.params with
    | true, .return_ (some v) :: before, .slot p none :: ps =>
      let more : List Stmt := if ps.isEmpty then [] else [.decl .var ps]
      let names : Stmt := .decl .var ((patternNames p).map fun x => .slot (.target (.name x)) none)
      let make (v : Expr) : Expr := .call (.func { f with body := before.reverse ++ [names] ++ more ++ [.expr (.assign none p v)] ++ g.body }) false as
      [make v, make (.await v)]
    | _, _, _ => []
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

mutual
partial def firstVisit (old new : Expr) : Visit (StateM Bool) where
  expr := firstExpr old new
  stmt s := (firstVisit old new).inStmt s
  stmts ss := ss.mapM (firstVisit old new).inStmt
  target
    | .name y => pure (.name y)
    | e => (firstVisit old new).inExpr e
partial def firstExpr (old new e : Expr) : StateM Bool Expr := do
  if ← get then return e
  if e == old then
    set true
    return new
  (firstVisit old new).inExpr e
end

/-- An expression with another one in the place where a part of it stands first. -/
def atFirst (old new e : Expr) : Option Expr := let (e, isDone) := (firstExpr old new e).run false; if isDone then some e else none

/-- An expression that could give what another one is after it, each with what it gives: `a.push(x)` is the new `a.length`, and `a.sort()` is `a`. -/
def givenBy (e : Expr) : List (Expr × Expr) := match e with
  | .call (.member a false (.name m)) false as =>
    if m == "push" || m == "unshift" then [(.member a false (.name "length"), e)]
    else if ["sort", "reverse", "fill", "set", "add", "copyWithin"].contains m then [(a, e)]
    else match a, as with
      | .name "Object", .expr o :: _ => if ["assign", "freeze", "seal", "defineProperty"].contains m then [(o, e)] else []
      | _, _ => []
  -- Maybe nobody needs the variable after that.
  | .assign none (.target (.name x)) v => [(.name x, v), (.name x, e)]
  | .assign _ (.target t) _ => [(t, e)]
  | .update _ up t => [(t, .update true up t)]
  | _ => []

/-- Shorter questions that often have the same answer as one about the type of something: only Strings have a method `big`, and only a String is the same as its text.
Nobody knows which methods a Number has in some engine, so the last kind is needed, too. -/
def typeTests (e : Expr) : List Expr :=
  let has (x : Expr) (ks : List String) : List Expr := ks.flatMap fun k => [.member x false (.name k), .chain (.member x true (.name k))]
  -- What has elements.
  let isFull (x : Expr) : List Expr := [.member x false (.computed zero), .chain (.member x true (.computed zero))] ++ has x ["length"]
  let about (op : BinaryOp) (x : Expr) (t : Units) : List Expr :=
    let yes := match Source.toText t with
      | "string" => has x ["big", "at"] ++ isFull x ++ [.binary .same x (.binary .add (.str []) x)]
      | "number" => .binary .same x (.unary .plus x) :: has x ["toFixed"]
      | "boolean" => [.binary .same x (.unary .not (.unary .not x))]
      | "function" => has x ["call"]
      | "object" => [x]
      | "undefined" => [.unary .not x, .binary .eq x .null]
      | _ => []
    if op == .same || op == .eq then yes
    else if op == .notSame || op == .ne then (if Source.toText t == "undefined" then [x, .binary .ne x .null] else yes.map (.unary .not ·))
    else []
  match e with
  | .binary op (.unary .typeof x) (.str t) | .binary op (.str t) (.unary .typeof x) => about op x t
  | .call (.member (.name "Array") _ (.name "isArray")) _ [.expr x] => has x ["at", "map"] ++ isFull x
  | .binary .instanceOf x (.name c) => match c with
    | "Map" => has x ["get"]
    | "Set" => has x ["has"]
    | "Array" => has x ["at", "map"]
    | "Promise" => has x ["then"]
    | "RegExp" => has x ["exec"]
    | "Date" => has x ["getTime"]
    | "Function" => has x ["call"]
    | "Error" | "TypeError" | "RangeError" | "SyntaxError" | "ReferenceError" => has x ["stack", "message"]
    | _ => []
  | _ => []

/-- Whether something is found, in the place of where it is or how often: `a.indexOf(x)>=0` is `a.includes(x)`. -/
def foundTests (e : Expr) : List Expr :=
  let asTest (f : Expr) : Option Expr := match f with
    | .call (.member a o (.name "indexOf")) o' as | .call (.member a o (.name "lastIndexOf")) o' as => some (.call (.member a o (.name "includes")) o' as)
    | .call (.member a o (.name "findIndex")) o' as | .member (.call (.member a o (.name "filter")) o' as) false (.name "length") => some (.call (.member a o (.name "some")) o' as)
    | _ => none
  match e with
  | .binary op a b => if [BinaryOp.same, .eq, .notSame, .ne, .lt, .gt, .le, .ge].contains op then match (asTest a).or (asTest b) with
      | some t => [t, .unary .not t]
      | none => []
    else []
  | .member (.call (.member a o (.name "filter")) o' as) false (.computed (.num 0)) => [.call (.member a o (.name "find")) o' as]
  | _ => []

/-- The last elements by numbers below zero. -/
def fromTheEnd (e : Expr) : List Expr :=
  let at_ (a : Expr) (n : Float) : Expr := .call (.member a false (.name "at")) false [.expr (negative n)]
  match e with
  | .member a false (.computed (.binary .sub (.member b false (.name "length")) (.num n)))
  | .call (.member a false (.name "charAt")) false [.expr (.binary .sub (.member b false (.name "length")) (.num n))] => if a == b then [at_ a (-n)] else []
  | .member (.call (.member a false (.name "slice")) false [.expr (.unary .minus (.num n))]) false (.computed (.num 0)) => [at_ a (-n)]
  | _ => []

/-- The tests of one value against others, one after the other: each of these with what is then, and what is else. -/
partial def testsOf (x : Expr) (e : Expr) : List (Expr × Expr) × Option Expr :=
  let value (c : Expr) : Option Expr := match c with
    | .binary .eq a b | .binary .same a b => if a == x then some b else if b == x then some a else none
    | _ => none
  match e with
  | .cond c a b => match value c with
    | some k => let (rest, other) := testsOf x b; ((k, a) :: rest, other)
    | none => ([], some e)
  | .binary .and c a => match value c with
    | some k => ([(k, a)], none)
    | none => ([], some e)
  | e => ([], some e)

/-- Tests of one value against others as a table: `x==1?a:x==2?b:c` is `{1:a,2:b}[x]||c`. The results can be functions, so that only one is evaluated. -/
def asTables (e : Expr) : List Expr :=
  -- What is compared first, and its name for the other tests.
  let subjects : List (Expr × Expr) := match e with
    | .cond (.binary op a b) .. => if op == .eq || op == .same then [a, b].flatMap fun x => match x with
        | .assign _ (.target t) _ => [(x, t)]
        | .name _ | .member .. | .call .. => [(x, x)]
        | _ => []
      else []
    | _ => []
  subjects.flatMap fun (first, x) =>
    let e := match e with
      | .cond (.binary op a b) t f => .cond (.binary op (if a == first then x else a) (if b == first then x else b)) t f
      | e => e
    let (tests, other) := testsOf x e
    if tests.length < 2 then [] else
    let key (k : Expr) : Key := match k with
      | .str s => .name (Source.toText s)
      | .num n => .name (numberName n)
      | k => .computed k
    let table (value : Expr → Expr) : List Expr :=
      let numbers := tests.zipIdx.all fun ((k, _), i) => k == .num i.toFloat
      .object (tests.map fun (k, a) => .value (key k) (value a)) :: if numbers then [.array (tests.map fun (_, a) => .expr (value a))] else []
    let given := [first, x].eraseDups.flatMap fun x => (table id).flatMap fun t =>
      let found : Expr := .member t false (.computed x)
      match other with
      | none => [found]
      | some d => [found, .binary .or found d, .binary .coalesce found d]
    let called := [first].flatMap fun x => (table fun a => .func (arrowOf [] a)).flatMap fun t =>
      let found : Expr := .member t false (.computed x)
      match other with
      | none => [.call found false [], .chain (.call found true [])]
      | some d => [.call found false [], .call (.binary .or found (.func (arrowOf [] d))) false []]
    given ++ called

/-- Steps with a table that is made where it is asked: a case in front of it goes into it, as `x==1?a:{2:b}[x]` is `{1:a,2:b}[x]`, and a copy that each entry begins with
comes out of it, as `{a:{...o,x},b:{...o,y}}[k]` is `{...o,...{a:{x},b:{y}}[k]}`. -/
def tableSteps (e : Expr) : List Expr :=
  let named (e : Expr) : Expr := match e with | .assign none (.target t) _ => t | e => e
  let key (k : Expr) : Key := match k with
    | .str s => .name (Source.toText s)
    | .num n => .name (numberName n)
    | k => .computed k
  -- The entries, what is looked up, and what is done with the answer.
  let asked (e : Expr) : Option (List Property × Expr × (Expr → Expr)) := match e with
    | .member (.object ps) false (.computed k) => some (ps, k, id)
    | .binary op (.member (.object ps) false (.computed k)) d => if op == .or || op == .coalesce then some (ps, k, fun e => .binary op e d) else none
    | _ => none
  let more := match e with
    | .cond (.binary op a b) x y =>
      let (hit, miss) := if op == .eq || op == .same then (x, y) else (y, x)
      if ![.eq, .same, .ne, .notSame].contains op then [] else match asked miss with
        | some (ps, k, rest) => [(a, b), (b, a)].filterMap fun (subject, v) =>
          if named subject == k then some (rest (.member (.object (.value (key v) hit :: ps)) false (.computed subject))) else none
        | none => []
    | _ => []
  let out := match asked e with
    | some (ps, k, _) =>
      let inner := ps.filterMap fun | .value k (.object (.spread s :: qs)) => some (k, s, qs) | _ => none
      match inner with
      | (_, s, _) :: _ =>
        if inner.length == ps.length && inner.all fun (_, t, _) => named t == named s then
          [.object [.spread s, .spread (.member (.object (inner.map fun (k, _, qs) => .value k (.object qs))) false (.computed k))]] else []
      | [] => []
    | none => []
  -- Two tables that are asked for the same thing are one.
  let joined := match e with
    | .binary op (.member (.object ps) false (.computed k)) d =>
      if op != .or && op != .coalesce then [] else
      let (d, rest) : Expr × (Expr → Expr) := match d with | .binary op' d x => if op' == op then (d, fun e => .binary op e x) else (d, id) | d => (d, id)
      match d with
      | .member (.object qs) false (.computed l) => if named k == l then [rest (.member (.object (ps ++ qs)) false (.computed k))] else []
      | _ => []
    | _ => []
  more ++ out ++ joined

/-- What an access to the result of a call could come to: one of the values that the call gets, as `f({a:x})[0].a` could be `x`. -/
def behindCall (e : Expr) : List Expr :=
  let rec given : Nat → Expr → List Item
    | 0, _ => []
    | n + 1, e => match e with
      | .member o _ _ => given n o
      | .call _ _ as | .new _ as => as
      | _ => []
  let rec inside : Nat → Expr → List Expr
    | 0, e => [e]
    | n + 1, e => e :: match e with
      | .object ps => ps.flatMap fun | .value _ v => inside n v | _ => []
      | .array is => is.flatMap fun | .expr v => inside n v | _ => []
      | .func f => match f.body with | [.return_ (some v)] => if f.arrow then inside n v else [] | _ => []
      | _ => []
  match e with
  | .member o _ _ => (given 5 o).flatMap fun | .expr a => inside 2 a | _ => []
  | _ => []

/-- One element of a list that is made there, or one property of such an object, after what the others do. -/
def afterOthers (e : Expr) : List Expr :=
  let pick (es : List Expr) (i : Nat) : List Expr := match es[i]? with
    | some it => [seqOf ((es.eraseIdx i).filter (fun e => !(effectOf e).isPure) ++ [it])]
    | none => []
  match e with
  | .member (.array is) _ (.computed (.num n)) =>
    let es := is.filterMap fun | .expr e => some e | _ => none
    if es.length == is.length then pick es n.toUInt64.toNat else []
  | .member (.object ps) _ (.name k) =>
    let vs := ps.filterMap fun | .value (.name j) v => some (j, v) | _ => none
    if vs.length == ps.length then ((vs.findIdx? (·.1 == k)).map fun i => pick (vs.map (·.2)) i).getD [] else []
  | _ => []

/-- A list of texts as one text that is split, or that has one letter for each. -/
def asSplit (is : List Item) : List Expr :=
  let texts := is.filterMap fun | .expr (.str s) => some s | _ => none
  if texts.length != is.length || texts.length < 3 then [] else
  if texts.all (·.length == 1) then [.array [.spread (.str texts.flatten)], .str texts.flatten] else
  if texts.length < 5 then [] else
  let isFree (u : Nat) : Bool := texts.all fun s => !s.contains u
  let join (u : Nat) : Expr := .member (.str ([u].intercalate texts)) false (.name "split")
  match (List.range 10).find? fun d => isFree (0x30 + d) with
  | some d => [.call (join (0x30 + d)) false [.expr (.num d.toFloat)]]
  | none => match [0x20, 0x2C, 0x7C, 0x3B].find? isFree with
    | some u => [.tagged (join u) [[u]] []]
    | none => []

/-- A function that goes through its `arguments` behind its parameters, as one with a list for the rest of them. -/
def withRest (f : Func) : List Func :=
  if f.arrow || f.rest.isSome then [] else
  let arguments : Expr := .name "arguments"
  let given := f.params.length - localsOf f
  let list : Expr := .name "%rest"
  let rest : Option Pattern := some (.target list)
  let padded (k : Nat) : Func := { f with params := f.params.take given ++ (List.range (k - given)).map fun i => .slot (.target (.name s!"%unused{i}")) none, rest, body := [] }
  -- `[].slice.call(arguments,1)`
  let isCopy (e : Expr) : Option Nat := match e with
    | .call (.member (.member _ _ (.name "slice")) _ (.name "call")) _ (.expr (.name "arguments") :: as) => match as with
      | [] => some 0
      | [.expr (.num k)] => some k.toUInt64.toNat
      | _ => none
    | .call (.member (.name "Array") _ (.name "from")) _ [.expr (.name "arguments")] | .array [.spread (.name "arguments")] => some 0
    | _ => none
  let copies := (gathered (fun e => (isCopy e).toList) f.body).toList.eraseDups
  let byCopy := match copies with
    | [k] => if k < given then [] else [{ padded k with body := mapped (fun e => if (isCopy e).isSome then list else e) f.body }]
    | _ => []
  -- `for(i=1;i<arguments.length;i++)f(arguments[i])`
  let byLoop := f.body.zipIdx.flatMap fun (s, j) => match s with
    | .for_ (some (.expr start)) (some (.binary .lt (.name i) n)) _ body =>
      -- The end can be a number already, where all calls give the same number of arguments.
      if !(n == .member arguments false (.name "length") || n matches .num _) then [] else
      match (partsOf start).findSome? fun | .assign none (.target (.name x)) (.num k) => if x == i then some k else none | _ => none with
      | some k =>
        let k := k.toUInt64.toNat
        if k < given then [] else
        let before := (partsOf start).filter fun | .assign none (.target (.name x)) _ => x != i | _ => true
        let inside : Visit Id := mapVisit fun e => match e with
          | .member (.name "arguments") false (.computed (.name x)) | .member (.name "arguments") false (.computed (.update _ true (.name x))) => if x == i then .name i else e
          | e => e
        [{ padded k with body := f.body.take j ++ headed before ++ [.forOf false (.assign (.target (.name i))) list (inside.inStmt body)] ++ f.body.drop (j + 1) }]
      | none => []
    | _ => []
  (byCopy ++ byLoop).map fun g => if looksAtArguments g then { g with params := f.params.take given ++ g.params.drop given } else g

/-- What could stand for a call: one of its arguments, or what a function comes to that is given to it, each after what the other arguments do. -/
def fromArguments (as : List Item) : List Expr :=
  let others (i : Nat) : List Expr := (as.eraseIdx i).filterMap fun | .expr a => if (effectOf a).isPure then none else some a | _ => none
  as.zipIdx.flatMap fun (a, i) => match a with
    | .expr (.func g) => match g.body with
      | [.return_ (some e)] => if g.async || g.generator then [] else e :: if (others i).isEmpty then [] else [seqOf (others i ++ [e])]
      | _ => []
    | .expr a => if (others i).isEmpty then [] else [seqOf (others i ++ [a])]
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
    | .str s =>
      let isNumber := !s.isEmpty && s.length < 16 && s.all (fun u => 0x30 ≤ u && u ≤ 0x39) && (s.length == 1 || s.head? != some 0x30)
      (if s.isEmpty then [zero] else [.str []]) ++ if isNumber then [.num (Source.toText s).toNat!.toFloat] else []
    | .name _ => [zero, one]
    | .this => [zero]
    | .template ts es => (List.range es.length).map (fun i => .template (ts.eraseIdx i) (es.eraseIdx i)) ++ (List.range es.length).map (fun i => .template (ts.eraseIdx (i + 1)) (es.eraseIdx i)) ++
        (if (ts.any fun t => !t.isEmpty) then (ts.zipIdx.filter fun p => !p.1.isEmpty).map (fun (_, i) => .template (ts.set i []) es) else [])
    | .array is => (without is).map .array ++ (match is with
        | [.spread (.call (.name "Array") _ [.expr (.num n)])] => if n ≤ 6 then [.array (List.replicate n.toUInt64.toNat (.expr zero))] else []
        | _ => []) ++ asSplit is
    | .object ps => (without ps).map .object
    | .call f opt as =>
      (match f with | .member o _ _ => [o] | .assign none _ v => [.call v opt as] | _ => []) ++
        fromArguments as ++ (without as).map (.call f opt ·) ++ otherCalls f as ++ typeTests e ++ fromTheEnd e ++
        (match f with
          | .member o opt' (.name m) => ((shorterMethods.find? (·.1 == m)).map fun p => p.2.map fun m' => Expr.call (.member o opt' (.name m')) opt as).getD []
          | _ => []) ++
        -- With one element there is nothing to go through.
        (match f, as with
          | .member a _ (.name _), [.expr (.func g)] => match g.params, g.body with
            | .slot (.target (.name x)) none :: _, [.return_ (some e)] =>
              [subst (fun y => if x == y then some (.member a false (.computed zero)) else none) e, subst (fun y => if x == y then some a else none) e]
            | _, _ => []
          | _, _ => []) ++
        -- A list of values can be given as one.
        (match as with | [.spread a] => [.call f opt [.expr a]] | _ => [])
    | .new f as => (without as).map (.new f ·) ++ [.call f false as]
    | .unary .not a => [a]
    | .unary .minus (.num x) => [.num x, .unary .minus one, zero, one]
    | .binary op a b =>
      typeTests e ++ foundTests e ++ tableSteps e ++ (match op with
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
      -- Two questions about types in the other order, each maybe a shorter one.
      (match b with
        | .cond d x y =>
          let (cs, ds) := (typeTests c, typeTests d)
          if cs.isEmpty && ds.isEmpty then [] else (c :: cs).flatMap fun c => (d :: ds).map fun d => .cond d x (.cond c a y)
        | _ => []) ++
      [.binary .and c a, .binary .or c b, .cond c b a] ++ (if b matches .num _ then [.binary .mul c a] else []) ++ (factored e).toList ++ asTables e ++ tableSteps e
    | .seq es => (without es).map seqOf ++
      -- `a.push(x),a.length` is `a.push(x)`.
      ((List.range es.length).flatMap fun i => ((es[i]?.map givenBy).getD []).flatMap fun (old, new) => (List.range 3).filterMap fun k => do
        let j := i + 1 + k
        let b ← atFirst old new (← es[j]?)
        return seqOf ((es.set j b).eraseIdx i)) ++ (List.range es.length).filterMap fun i =>
      -- `f(x),x++` is `f(x++)`, and `a,f()` is `f(a)`.
      match (es[i]? : Option Expr), (es[i + 1]? : Option Expr) with
      | some a, some (.update _ up (.name x)) => (atLastRead x (.update false up (.name x)) a).map fun a => seqOf (es.take i ++ [a] ++ es.drop (i + 2))
      | some a, some (.call f false []) => some (seqOf (es.take i ++ [.call f false [.expr a]] ++ es.drop (i + 2)))
      -- The other way round, where the order doesn't matter.
      | some (.call f false []), some a => some (seqOf (es.take i ++ [.call f false [.expr a]] ++ es.drop (i + 2)))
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
    | .member o opt k => foundTests e ++ fromTheEnd e ++ tableSteps e ++ behindCall e ++ afterOthers e ++ if opt then [.member o false k] else []
    | .chain e => [e]
    | .func f =>
      (withoutParameter f).map .func ++ (if f.body.isEmpty then [] else [.func { f with body := [] }]) ++
        (match f.body with | [.return_ (some e)] => if f.arrow && !f.async && !f.generator then [e] else [] | _ => []) ++ (if f.async then [.func { f with async := false }] else []) ++
        (destructured f).map .func ++ (withRest f).map .func ++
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

/-- A list of the keys of an object that something is done with, as a loop through them. -/
def overKeys (e : Expr) : List (List Stmt) :=
  let es := partsOf e
  es.zipIdx.flatMap fun (e, i) =>
    let loop (x : String) (o body : Expr) : List Stmt :=
      headed (es.take i) ++ [.decl .var [.slot (.target (.name x)) none], .forIn (.assign (.target (.name x))) o (.expr body)] ++ headed (es.drop (i + 1))
    match e with
    | .call (.member (.call (.member (.name "Object") _ (.name m)) _ [.expr o]) _ (.name f)) _ [.expr (.func g)] =>
      if f != "map" && f != "forEach" then [] else
      match m, g.params, g.body with
      | "keys", [.slot (.target (.name x)) none], [.return_ (some body)] => [loop x o body]
      | "values", [.slot (.target (.name x)) none], [.return_ (some body)] =>
        let k := x ++ "%key"
        [loop k o (subst (fun y => if y == x then some (.member o false (.computed (.name k))) else none) body)]
      | "entries", [.slot (.array [.slot (.target (.name k)) none, .slot (.target (.name v)) none] none) none], [.return_ (some body)] =>
        [loop k o (subst (fun y => if y == v then some (.member o false (.computed (.name k))) else none) body)]
      | _, _, _ => []
    | _ => []

/-- What can stand for a statement, as lists of statements. -/
def otherStmts (s : Stmt) : List (List Stmt) :=
  (asMap s).map (fun s => [s]) ++ [[]] ++ match s with
  | .expr e => overKeys e ++ match splitLast (partsOf e) with
    | (es, .await (.call (.member (.name "Promise") _ (.name "reject")) _ [.expr x])) => [headed es ++ [.throw x]]
    | _ => []
  | .if_ c a b =>
    [[a]] ++ (b.map fun b => [b]).toList ++ [[.expr c]] ++ (if b.isSome then [[.if_ c a none]] else []) ++
      -- The condition in the head of a loop.
      (match a, b with
        | .for_ start t st body, none =>
          let first := match start with
            | some (.expr e) => match partsOf e with
              | p :: ps => [[Stmt.for_ (some (.expr (.binary .and c e))) t st body]] ++ if ps.isEmpty then [] else [[.for_ (some (.expr (seqOf (.binary .and c p :: ps)))) t st body]]
              | [] => []
            | none => [[.for_ (some (.expr c)) t st body]]
            | _ => []
          first ++ (t.map fun t => [.for_ start (some (.binary .and c t)) st body]).toList
        | _, _ => [])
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
        | some st@(.assign (some _) (.target (.name x)) _), .expr e => ((atFirst (.name x) st e).map fun e => [Stmt.for_ start test none (.expr e)]).toList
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
  | .return_ (some e) => [[.return_ none], [.expr e]] ++ overKeys e
  | .throw e => [[.expr e]]
  | .try_ b h f => [b, b ++ f.getD []] ++ (h.map fun h => h.body).toList ++ (h.map fun h => [Stmt.try_ b (some { h with body := [] }) f]).toList ++
      (if f.isSome && h.isSome then [[.try_ b h none]] else []) ++ (h.bind fun h => h.param.map fun _ => [Stmt.try_ b (some { h with param := none }) f]).toList
  | .switch e cs => (without cs).map (fun cs => [.switch e cs]) ++ cs.map (·.body.filter fun | .break_ none => false | _ => true)
  | .class_ c => (without c.elements).map (fun es => [.class_ { c with elements := es }]) ++
      -- A class can share the name of a variable when it is the value of one.
      (c.name.map fun x => [Stmt.decl .var [.slot (.target (.name x)) none], .expr (.assign none (.target (.name x)) (.class_ { c with name := none }))]).toList
  | .func f => (withoutParameter f ++ withRest f).map fun f => [.func f]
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
/-- The script with one change in an expression, in all ways. `put` gives the script with something else in the expression's place, so what isn't changed is there only
once. -/
partial def varyExpr (put : Expr → Script) (e : Expr) : StateM (Array Variant) Unit := do
  for x in otherExprs e do modify (·.push (changeOf e x, fun _ => put x))
  for (p, other) in (holes.inExpr e).parts do varyPart (fun x => put (other x)) p

partial def varyPart (put : Part → Script) : Part → StateM (Array Variant) Unit
  | .expr e => varyExpr (fun x => put (.expr x)) e
  | .stmt s => varyStmt (fun ss => put (.stmt (match ss with | [s] => s | ss => .block ss))) s
  | .stmts ss => varyStmts (fun ss => put (.stmts ss)) ss
  | .target (.name _) => pure ()
  | .target e => do for (p, other) in (holes.inExpr e).parts do varyPart (fun x => put (.target (other x))) p

partial def varyStmt (put : List Stmt → Script) (s : Stmt) : StateM (Array Variant) Unit := do
  for new in otherStmts s do modify (·.push (.statement s new, fun _ => put new))
  for (p, other) in (holes.inStmt s).parts do varyPart (fun x => put [other x]) p

partial def varyStmts (put : List Stmt → Script) (ss : List Stmt) : StateM (Array Variant) Unit := do
  for (s, i) in ss.zipIdx do varyStmt (fun new => put (ss.take i ++ new ++ ss.drop (i + 1))) s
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
def rotations (c : Ctx) (ss : Script) : List Made :=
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
          let first : Made := fun _ => put (before ++ own)
          let written := (before.flatMap fun e => (effectOf e).writes).eraseDups
          let starts := written.filterMap fun x => ((settingsOf x ss).find? isConstant).map fun v => (x, v)
          let withStarts := starts.foldl (fun (all : List Made) (x, v) => all ++ all.flatMap fun made => (otherStarts v).map fun w _ =>
            mapped (fun e => if e == .assign none (.target (.name x)) v then .assign none (.target (.name x)) w else e) (made ())) [first]
          (fun _ => put (own ++ before)) :: withStarts
    | _ => []

/-- The place of the part that differs. -/
def hole : Expr := .name "%hole"

/-- An expression without what is in its parts. -/
def skeleton (e : Expr) : Expr :=
  let v : Visit Id := { expr := fun _ => .null, stmt := fun _ => .empty, stmts := fun _ => [], target := fun e => match e with | .name _ => e | _ => .null }
  v.inExpr e

/-- What two expressions have in common, with a hole where they differ. The state has what stands there in each of them, and there is only one such pair, which can be
there more than once. -/
partial def commonOf (a b : Expr) : StateT (Option (Expr × Expr)) Option Expr := do
  if a == b then return a
  let before ← get
  -- In their parts, if that leaves only one difference, and as a whole if not.
  let inside : Option (Expr × Option (Expr × Expr)) :=
    if skeleton a != skeleton b then none else
    let others := (holes.inExpr b).parts.map (·.1)
    let next {α : Type} (take : Part → Option α) (f : α → StateT (Option (Expr × Expr)) Option α) : StateT (List Part) (StateT (Option (Expr × Expr)) Option) α := do
      let p :: ps ← get | failure
      set ps
      let some x := take p | failure
      f x
    let v : Visit (StateT (List Part) (StateT (Option (Expr × Expr)) Option)) :=
      { expr := fun e => next (fun | .expr x => some x | _ => none) (commonOf e)
        stmt := fun s => next (fun | .stmt x => some x | _ => none) fun x => if s == x then pure s else failure
        stmts := fun ss => next (fun | .stmts x => some x | _ => none) fun x => if ss == x then pure ss else failure
        target := fun e => next (fun | .target x => some x | _ => none) fun x => if e == x then pure e else commonOf e x }
    (((v.inExpr a).run others).run before).map fun ((e, _), s) => (e, s)
  match inside with
  | some (e, s) => set s; return e
  | none => match before with
    | none => set (some (a, b)); return hole
    | some pair => if pair == (a, b) then return hole else failure

/-- What stands in the hole of a pattern when that is made an expression. -/
def filling (pattern e : Expr) : Option Expr :=
  match (commonOf pattern e).run none with
  | some (_, some (.name "%hole", x)) => some x
  | _ => none

/-- A function without one of its parameters, and its calls without that argument. Where every call gives the same, the function knows it. Where the calls give the same
but for one part, the function gets only that: `f(a[1]),f(a[2])` is `f(1),f(2)`. -/
def parameterless (c : Ctx) (ss : Script) : List Made :=
  (constantsIn c ss).flatMap fun (x, v) => match v with
    | .func f => if c.called[x]?.isNone then [] else (List.range f.params.length).flatMap (of x f)
    | _ => []
where
  of (x : String) (f : Func) (i : Nat) : List Made :=
        let given : List (Option Item) := (gathered (fun | .call (.name g) _ as => if g == x then [as[i]?] else [] | _ => []) ss).toList
        let p := match f.params[i]? with | some (.slot (.target (.name p)) _) => p | _ => ""
        let others := given.filter fun | some (.expr (.name q)) => q != p | _ => true
        let same : Option Expr := match others with
          | some (.expr a) :: rest => if rest.all (· == some (.expr a)) then some a else none
          | _ => none
        let without_ (known : Option Expr) : Made := fun _ =>
          let body := match known with
            | some a => f.body.map (substStmt fun y => if y == p then some a else none)
            | none => if occursIn p f.body > 0 then .decl .var [.slot (.target (.name p)) none] :: f.body else f.body
          mapped (fun e => match e with
            | .call (.name g) opt as => if g != x then e else
              let call : Expr := .call (.name g) opt (as.eraseIdx i)
              -- What the argument does is done before the call.
              match as[i]? with
              | some (.expr a) => if known.isSome || (effectOf a).isPure then call else .seq [a, call]
              | _ => call
            | .assign none (.target (.name g)) (.func h) => if g == x then .assign none (.target (.name g)) (.func { h with params := h.params.eraseIdx i, body }) else e
            | e => e) ss
        -- What the arguments have in common.
        let pattern : Option Expr := match others with
          | some (.expr a) :: rest => rest.foldl (fun (m : Option Expr) b => match m, b with
              | some m, some (.expr b) => if (filling m b).isSome || m == b then some m else match (commonOf a b).run none with
                | some (e, some _) => if e == hole then none else some e
                | _ => none
              | _, _ => none) (some a)
          | _ => none
        let partly : List Made := match pattern with
          | some m =>
            if p == "" || same.isSome || !others.all fun | some (.expr a) => (filling m a).isSome | _ => false then [] else
            [fun _ =>
              let body := f.body.map (substStmt fun y => if y == p then some (subst (fun z => if z == "%hole" then some (.name p) else none) m) else none)
              mapped (fun e => match e with
                | .call (.name g) opt as => if g == x then .call (.name g) opt (as.zipIdx.map fun (a, j) => match a with
                    | .expr a => .expr (if i == j then (filling m a).getD a else a)
                    | a => a) else e
                | .assign none (.target (.name g)) (.func h) => if g == x then .assign none (.target (.name g)) (.func { h with body }) else e
                | e => e) ss]
          | none => []
        (if same.any (isTimeless c.usage) then [] else [without_ none]) ++ (same.map fun a => without_ (some a)).toList ++ partly

/-- A variable with its value in every place where it is read. -/
def spread (c : Ctx) (ss : Script) : List Made :=
  (constantsIn c ss).filterMap fun (x, v) =>
    let n := c.usage.readsOf x
    if n == 0 || occurs x v > 0 || n * lengthOf v > 400 then none
    else some fun _ => mapped (fun e => match e with
      | .name y => if y == x then v else e
      | e => e) ss

/-- Two variables of one function as one. -/
def mergedVariables (ss : Script) (scopes : Scopes) : List Made :=
  let classes := lexicalNames ss
  (groupsOf scopes).flatMap fun xs => let xs := xs.filter fun x => !classes.contains x; xs.flatMap fun x => xs.filterMap fun y => if x == y then none else some fun _ => ss.map (mergeStmt x y)

/-- What stands more than once, as a variable. -/
def shared (c : Ctx) (ss : Script) : List Made :=
  let key (e : Expr) : String := Source.toText (Facts.Syntax.print [.expr e])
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
  let wholes : List Made := whole.map fun e _ => add e (mapped (fun f => if f == e then .name "%shared" else f) ss)
  let keys : List Made := long.map fun x _ =>
    add (.text x) (mapped (fun | .member o opt (.name y) => if y == x then .member o opt (.computed (.name "%shared")) else .member o opt (.name y) | e => e) ss)
  wholes ++ keys

/-- What is done more than once, as a function. -/
def outlined (ss : Script) : List Made :=
  let key (e : Expr) : String := Source.toText (Facts.Syntax.print [.expr e])
  let found := gathered (fun e => match e with
    | .assign .. | .call .. | .template .. | .binary .. | .cond .. | .object _ | .array _ | .new .. => let k := key e; if k.length ≥ 10 then [(k, e)] else []
    | _ => []) ss
  let counts := found.foldl (fun (m : Std.HashMap String (Nat × Expr)) (k, e) => m.insert k ((m.getD k (0, e)).1 + 1, e)) {}
  let whole := counts.toList.filterMap fun (k, n, e) => if n ≥ 2 then some (k, e) else none
  (whole.mergeSort fun a b => a.1.length ≥ b.1.length).map fun (_, e) _ =>
    let f : Func := { name := none, arrow := true, async := false, generator := false, params := [], rest := none, body := [.return_ (some e)] }
    .decl .var [.slot (.target (.name "%done")) none] :: .expr (.assign none (.target (.name "%done")) (.func f)) ::
      mapped (fun g => if g == e then .call (.name "%done") false [] else g) ss

/-- What is done more than once with one part that differs, as a function that gets this part: `t.textContent=a,t.textContent=b` is `f=x=>t.textContent=x,f(a),f(b)`. -/
def outlinedWith (scopes : Scopes) (ss : Script) : List Made :=
  let size (e : Expr) : Nat := (Facts.Syntax.print [.expr e]).length
  let all := (gathered (fun e => match e with
    | .assign .. | .call .. | .template .. | .binary .. | .cond .. | .new .. | .member .. | .object _ | .array _ => if size e ≥ 12 then [e] else []
    | _ => []) ss).toList
  let groups := all.foldl (fun (m : Std.HashMap String (List Expr)) e => let k := (toString (size (skeleton e))) ++ Source.toText (Facts.Syntax.print [.expr (skeleton e)])
    m.insert k (e :: m.getD k [])) {}
  let patterns := (groups.toList.map (·.2)).flatMap fun es =>
    let es := (es.reverse.eraseDups).take 24
    es.zipIdx.flatMap fun (a, i) => ((es.drop (i + 1)).take (if i < 3 then 24 else 2)).filterMap fun b => match (commonOf a b).run none with
      | some (e, some _) => if e == hole then none else some e
      | _ => none
  -- The function stands at the start of the script, so it sees only what is seen there.
  let isOutside (x : String) : Bool := match scopes.variables[x]? with | some v => v.scope == 0 | none => x != "arguments"
  let needs : Expr → List String := fun
    | .name x => [x]
    | .this | .yield _ | .await _ | .yieldAll _ | .super => ["arguments"]
    | _ => []
  let usable (e : Expr) : Bool := (gathered needs [.expr e]).all fun x => x == "%hole" || isOutside x
  let worth := (patterns.eraseDups.filter usable).filterMap fun p =>
    let saved := all.foldl (fun n e => match filling p e with | some x => n + size e - min (size e) (size x + 3) | none => n) 0
    let cost := size p + 8
    if saved > cost then some (p, saved - cost) else none
  ((worth.mergeSort fun a b => a.2 ≥ b.2).take 24).map fun (p, _) _ =>
    let f : Func := { name := none, arrow := true, async := false, generator := false, params := [.slot (.target hole) none], rest := none, body := [.return_ (some p)] }
    .decl .var [.slot (.target (.name "%with")) none] :: .expr (.assign none (.target (.name "%with")) (.func f)) ::
      mapped (fun e => match filling p e with | some x => .call (.name "%with") false [.expr x] | none => e) ss

mutual
partial def stepVisit (x : String) (up : Bool) : Visit (StateM Bool) where
  expr := stepExpr x up
  stmt s := (stepVisit x up).inStmt s
  stmts ss := ss.mapM (stepVisit x up).inStmt
  target
    | .name y => pure (.name y)
    | e => (stepVisit x up).inExpr e
partial def stepExpr (x : String) (up : Bool) (e : Expr) : StateM Bool Expr := do
  if e == .binary (if up then .add else .sub) (.name x) one then
    if ← get then return .name x
    set true
    return .update true up (.name x)
  else (stepVisit x up).inExpr e
end

/-- Where `x-1` stands more than once, the first one is `--x` and the others are `x`. -/
def stepped (ss : Script) : List Made :=
  let all := (gathered (fun | .binary .add (.name x) (.num 1) => [(x, true)] | .binary .sub (.name x) (.num 1) => [(x, false)] | _ => []) ss).toList
  (all.eraseDups.filter fun p => all.countP (· == p) ≥ 2).map fun (x, up) _ => (ss.mapM (stepVisit x up).inStmt).run' false

/-- A call of a function that needs nothing, in the place of another call. -/
def rerouted (c : Ctx) (ss : Script) : List Made :=
  let fs := (constantsIn c ss).filterMap fun (x, v) => match v with | .func f => if f.params.length ≤ localsOf f then some x else none | _ => none
  if fs.isEmpty then [] else
  let calls := (gathered (fun | .call f o as => [Expr.call f o as] | _ => []) ss).toList.eraseDups
  calls.flatMap fun e => fs.filterMap fun f => let g := Expr.call (.name f) false []; if e == g then none else some fun _ => mapped (fun h => if h == e then g else h) ss

/-- A variable in the place of something that could have its value. -/
def reused (scopes : Scopes) (ss : Script) : List Made :=
  let parts := (gathered (fun e => match e with
    | .member .. | .call .. | .binary .. | .cond .. | .assign .. => if (Facts.Syntax.print [.expr e]).length ≤ 60 then [e] else []
    | _ => []) ss).toList.eraseDups
  let names := scopes.order.toList
  if parts.length * names.length > 2000 then [] else
  parts.flatMap fun e => names.map fun x _ => mapped (fun f => if f == e then .name x else f) ss

/-- All values that the script gives to a variable, also where somebody uses them at once. -/
def valuesOf (x : String) (ss : Script) : List Expr := (gathered (fun | .assign none (.target (.name y)) v => if x == y then [v] else [] | _ => []) ss).toList

/-- Variables whose values are all of one kind that `take` knows, each with what that gives. -/
def variablesOfKind {α : Type} (c : Ctx) (scopes : Scopes) (ss : Script) (take : Expr → Option α) : List (String × List α) :=
  scopes.order.toList.filterMap fun x => do
    let vs := valuesOf x ss
    guard (!vs.isEmpty && c.usage.updatesOf x == 0 && vs.length == c.usage.writesOf x)
    return (x, ← vs.mapM take)

/-- The names and values of an object that is made there. -/
def fieldsOf (ps : List Property) : Option (List (String × Expr)) := ps.mapM fun
  | .value (.name k) e => some (k, e)
  | .method (.name k) .method f => if usesOwn f || f.generator then none else some (k, .func { f with arrow := true })
  | _ => none

/-- An object that only its properties are asked of, as variables. Where it gets another value, all of them do, one after the other from the first to the last, or from
the last to the first. -/
partial def dissolved (c : Ctx) (scopes : Scopes) (ss : Script) : List Made :=
  let rec keysIn (x : String) : Expr → Option (List String)
    | .object ps => (fieldsOf ps).map fun fs => fs.map (·.1)
    | .cond _ a b => do return (← keysIn x a) ++ (← keysIn x b)
    | .seq es => match es.getLast? with | some (.object ps) => (fieldsOf ps).map fun fs => fs.map (·.1) | _ => none
    | .name y => if x == y then some [] else none
    | _ => none
  let candidates := scopes.order.toList.filterMap fun x => do
    let vs := valuesOf x ss
    guard (!vs.isEmpty && c.usage.updatesOf x == 0 && vs.length == c.usage.writesOf x)
    let keys := (← vs.mapM (keysIn x)).flatten.eraseDups
    -- All places where it stands: a property of it, a copy, a pattern that takes it apart, and where it is itself again.
    let uses := (gathered (fun e => match e with
      | .member (.name y) false (.name _) => if y == x then [()] else []
      | .object ps => ps.filterMap fun | .spread (.name y) => if y == x then some () else none | _ => none
      | .assign none (.object ps none) (.name y) => if y == x && ps.all (· matches .mk (.name _) _ none) then [()] else []
      | .assign none (.target (.name y)) v => if y == x then (gathered (fun | .name z => if z == x then [()] else [] | _ => []) [.expr (ends v)]).toList else []
      | _ => []) ss).size
    guard (!keys.isEmpty && uses ≥ c.usage.readsOf x)
    return (x, keys)
  candidates.flatMap fun (x, keys) => [false, true].map fun isBackward _ =>
    let name (k : String) : String := x ++ "%" ++ k
    let all : Expr := .object (keys.map fun k => .value (.name k) (.name (name k)))
    let rec put : Expr → Expr
      | .object ps => match fieldsOf ps with
        | some fields =>
          let sets := (fields ++ (keys.filter fun k => !fields.any (·.1 == k)).map fun k => (k, Expr.undefined)).map fun (k, v) => Expr.assign none (.target (.name (name k))) v
          seqOf ((if isBackward then sets.reverse else sets) ++ [zero])
        | none => .object ps
      | .cond t a b => .cond t (put a) (put b)
      | .seq es => match es.getLast? with | some (.object ps) => seqOf (es.dropLast ++ [put (.object ps)]) | _ => .seq es
      | e => if e == .name x then zero else e
    .decl .var (keys.map fun k => .slot (.target (.name (name k))) none) :: mapped (fun e => match e with
      | .member (.name y) false (.name k) => if y == x then .name (name k) else e
      | .assign none (.target (.name y)) o => if y != x then e else .seq [put o, all]
      | .assign op (.target (.member (.name y) false (.name k))) v => if y == x then .assign op (.target (.name (name k))) v else e
      | .assign none (.object ps none) (.name y) => if y != x then e else seqOf (ps.filterMap fun | .mk (.name k) p none => some (.assign none p (.name (name k))) | _ => none)
      | .update p up (.member (.name y) false (.name k)) => if y == x then .update p up (.name (name k)) else e
      | .object ps => .object (ps.map fun | .spread (.name y) => if y == x then .spread all else .spread (.name y) | p => p)
      | e => e) ss
where
  /-- The parts that an expression can come to, as one. -/
  ends : Expr → Expr
    | .cond _ a b => .array [.expr (ends a), .expr (ends b)]
    | .name x => .name x
    | _ => zero

mutual
/-- Patterns that ask for one property, as the pattern for that. -/
partial def openedPattern (k : String) : Pattern → Pattern
  | .object [.mk (.name x) p init] none => if x == k && init.isNone then openedPattern k p else .object [.mk (.name x) (openedPattern k p) init] none
  | .object ps rest => .object (ps.map fun | .mk x p init => .mk x (openedPattern k p) init) (rest.map (openedPattern k))
  | .array ps rest => .array (ps.map (openedSlot k)) (rest.map (openedPattern k))
  | p => p
partial def openedSlot (k : String) : Slot → Slot
  | .slot p init => .slot (openedPattern k p) init
  | s => s
end

/-- Whether a pattern asks for a property together with others. -/
partial def asksWithOthers (k : String) : Pattern → Bool
  | .object ps rest => (ps.length + rest.toList.length > 1 && ps.any fun | .mk (.name x) .. => x == k | _ => false) || ps.any fun | .mk _ p _ => asksWithOthers k p
  | .array ps _ => ps.any fun | .slot p _ => asksWithOthers k p | _ => false
  | _ => false

/-- Objects with one property as what is in it. -/
def unwrapped (ss : Script) : List Made :=
  let objects := gathered (fun | .object ps => [ps] | _ => []) ss
  let keys := (objects.toList.flatMap fun ps => ps.filterMap fun | .value (.name k) _ => some k | _ => none).eraseDups
  keys.filterMap fun k =>
    let isAlone := objects.all fun ps => match ps with
      | [.value (.name _) _] => true
      | ps => !ps.any fun | .value (.name k') _ => k == k' | .spread _ => true | _ => false
    let asks := (gathered (fun | .func f => f.params.filterMap (fun | .slot p _ => some p | _ => none) | .assign _ p _ => [p] | _ => []) ss).any (asksWithOthers k)
    if !isAlone || asks then none
    else some fun _ => mapped (fun e => match e with
      | .object [.value (.name k') v] => if k == k' then v else e
      | .member o _ (.name k') => if k == k' then o else e
      | .func f => .func { f with params := f.params.map (openedSlot k) }
      | .assign op p v => .assign op (openedPattern k p) v
      | e => e) ss

/-- An expression that becomes a call of a function of the script: one of its parts is given to it, together with the rest. -/
def recalled (c : Ctx) (ss : Script) : List Made :=
  let fs := (constantsIn c ss).filterMap fun (x, v) => match v with | .func f => if f.params.length ≥ 2 then some x else none | _ => none
  if fs.isEmpty then [] else
  let places := (gathered (fun | .object ps => if ps.length ≥ 2 then [ps] else [] | _ => []) ss).toList.eraseDups
  places.flatMap fun ps => (List.range ps.length).flatMap fun i => match (ps[i]? : Option Property) with
    | some (.value _ v) => fs.flatMap fun f =>
      let rest := Expr.object (ps.eraseIdx i)
      [[rest, v], [v, rest]].map fun as _ => mapped (fun e => if e == .object ps then .call (.name f) false (as.map .expr) else e) ss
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

/-- A property that only one object has is a variable: a new one, or one that the script puts the property into. Where it always has the value of the same variable, it is
that one. -/
def propertiesAsVariables (ss : Script) : List Made :=
  let written := (gathered (fun | .assign _ (.target (.member _ _ (.name k))) _ | .update _ _ (.member _ _ (.name k)) => [k] | _ => []) ss).toList.eraseDups
  let made := (gathered (fun | .object ps => ps.filterMap (fun | .value (.name k) v => some (k, v) | _ => none) | _ => []) ss).toList
  let copies := (gathered (fun | .assign none (.target (.name x)) (.member _ _ (.name k)) => [(k, x)] | _ => []) ss).toList
  let without_ (k : String) (ps : List Property) : List Property := ps.filter fun | .value (.name k') _ => k != k' | _ => true
  (written ++ made.map (·.1)).eraseDups.flatMap fun k =>
    let as (x : String) (ss : Script) : Script := mapped (fun e => match e with
      | .member _ _ (.name k') => if k == k' then .name x else e
      | .assign op (.target (.member _ _ (.name k'))) v => if k == k' then .assign op (.target (.name x)) v else e
      | .update p up (.member _ _ (.name k')) => if k == k' then .update p up (.name x) else e
      | .object ps => match ps.findSome? fun | .value (.name k') v => if k == k' then some v else none | _ => none with
        | some v => .seq [.assign none (.target (.name x)) v, .object (without_ k ps)]
        | none => e
      | e => e) ss
    (fun _ => withVariables [("%" ++ k, none)] (as ("%" ++ k) ss)) ::
      (((copies.filter (·.1 == k)).map (·.2)).eraseDups.map fun x _ => as x ss) ++
      (match ((made.filter (·.1 == k)).map (·.2)).eraseDups with
        | [.name x] => if written.contains k then [] else [fun _ => mapped (fun e => match e with
          | .member _ _ (.name k') => if k == k' then .name x else e
          | .object ps => .object (without_ k ps)
          | e => e) ss]
        | _ => [])

/-- What a table has at a key that is computed, as a variable. Often only one key is in use at a time. -/
def entriesAsVariables (c : Ctx) (ss : Script) : List Made :=
  (constantsIn c ss).filterMap fun (x, v) =>
    if !(v matches .object [] | .array []) then none else
    let uses := (gathered (fun | .member (.name y) _ (.computed _) => if x == y then [()] else [] | _ => []) ss).size
    if uses == 0 || uses < c.usage.readsOf x then none else some fun _ =>
      let it := x ++ "%entry"
      withVariables [(it, none)] <| mapped (fun e => match e with
        | .member (.name y) _ (.computed _) => if x == y then .name it else e
        | .assign op (.target (.member (.name y) _ (.computed _))) v => if x == y then .assign op (.target (.name it)) v else e
        | .update p up (.member (.name y) _ (.computed _)) => if x == y then .update p up (.name it) else e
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

/-- A method that only one class or object has, as a function that gets its *this* as an argument when it needs one. Each with its name. -/
def methodsAsFunctions (ss : Script) : List (String × Made) :=
  let all := (gathered methodsOf ss).toList ++ (classesIn ss).flatMap fun c => methodsOf (.class_ c)
  let names := memberNames ss
  all.filterMap fun (k, f) =>
    let calls := (gathered (fun | .call (.member _ _ (.name k')) _ _ => if k == k' then [()] else [] | _ => []) ss).size
    let definitions := (all.filter (·.1 == k)).length
    let assigned := (gathered (fun | .assign none (.target (.member _ _ (.name k'))) _ => if k == k' then [()] else [] | _ => []) ss).size
    if definitions != 1 || calls == 0 || ((names.find? (·.1 == k)).map (·.2)).getD 0 > calls || f.generator || f.async then none else some <| (k, ·) fun _ =>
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
    withVariables [(x, some (.func g))] ss

/-- A function that gets an object and takes one property out of it, as one that asks for the property where it needs it. -/
def askingFor (k : String) (f : Func) : Func :=
  let asks (p : Slot) : Bool := match p with
    | .slot (.object ps none) none => ps.any fun | .mk (.name k') .. => k == k' | _ => false
    | _ => false
  (destructured f).foldl (fun (g : Func) h => if g.params.any asks && !h.params.any asks then h else g) f

/-- A getter that only one class or object has, as a function. Each with its name. -/
def gettersAsFunctions (ss : Script) : List (String × Made) :=
  let of (e : Expr) : List (String × Func) := match e with
    | .object ps => ps.filterMap fun | .method (.name k) .get f => some (k, f) | _ => none
    | .class_ c => c.elements.filterMap fun | .method _ (.name k) .get f => some (k, f) | _ => none
    | _ => []
  let all := (gathered of ss).toList ++ (classesIn ss).flatMap fun c => of (.class_ c)
  all.filterMap fun (k, f) =>
    if (all.filter (·.1 == k)).length != 1 then none else some <| (k, ·) fun _ =>
    let ss := mapped (fun | .func g => .func (askingFor k g) | e => e) ss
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
    withVariables [(x, some (.func g))] ss

/-- An array of which only some elements are asked by their numbers, as variables. Where it gets another value, all of them do. -/
def arraysAsVariables (c : Ctx) (scopes : Scopes) (ss : Script) : List Made :=
  let elementsOf (e : Expr) : Option (List Expr) := match e with
    | .array is => is.mapM fun | .expr e => some e | _ => none
    | _ => none
  (variablesOfKind c scopes ss elementsOf).filterMap fun (x, all) =>
    let places := gathered (fun
      | .member (.name y) false (.computed (.num n)) | .assign _ (.target (.member (.name y) false (.computed (.num n)))) _ | .update _ _ (.member (.name y) false (.computed (.num n))) =>
        if x == y then [n] else []
      | _ => []) ss
    if places.size < c.usage.readsOf x then none else some fun _ =>
    let name (n : Float) : String := x ++ "%" ++ numberName n
    let size := (all.map (·.length)).foldl max 0
    let names := (List.range size).map fun i => name i.toFloat
    .decl .var ((places.toList.map name ++ names).eraseDups.map fun x => .slot (.target (.name x)) none) :: mapped (fun e => match e with
      | .member (.name y) false (.computed (.num n)) => if x == y then .name (name n) else e
      | .assign op (.target (.member (.name y) false (.computed (.num n)))) v => if x == y then .assign op (.target (.name (name n))) v else e
      | .update p up (.member (.name y) false (.computed (.num n))) => if x == y then .update p up (.name (name n)) else e
      | .assign none (.target (.name y)) a => if x != y then e else match elementsOf a with
        | some es => .seq ((names.zip (es ++ List.replicate (size - es.length) .undefined)).map (fun (y, v) => .assign none (.target (.name y)) v) ++ [.array (names.map fun y => .expr (.name y))])
        | none => e
      | e => e) ss

mutual
/-- Another expression for one that stands in some places, in one of these. -/
partial def nthVisit (old new : Expr) (k : Nat) : Visit (StateM Nat) where
  expr := nthExpr old new k
  stmt s := (nthVisit old new k).inStmt s
  stmts ss := ss.mapM (nthVisit old new k).inStmt
  target
    | .name y => pure (.name y)
    | e => (nthVisit old new k).inExpr e
partial def nthExpr (old new : Expr) (k : Nat) (e : Expr) : StateM Nat Expr := do
  if e == old then
    let n ← modifyGet fun n => (n, n + 1)
    return if n == k then new else e
  (nthVisit old new k).inExpr e
end

/-- Whether an expression is made of constants alone. -/
partial def isLiteral (v : Expr) : Bool := isConstant v || match v with
  | .object ps => ps.all fun | .value (.name _) v => isLiteral v | _ => false
  | .array is => is.all fun | .expr v => isLiteral v | _ => false
  | _ => false

/-- A variable of the script that gets a constant somewhere in a function has it from the start, and not there. -/
def setAtStart (scopes : Scopes) (ss : Script) : List Made :=
  let isOutside (x : String) : Bool := (scopes.variables[x]?.map fun v => v.scope == 0).getD false
  let sets (e : Expr) : List Expr := match e with
    | .assign none (.target (.name x)) v => if isLiteral v && isOutside x then [e] else []
    | _ => []
  let inside := (gathered (fun e => match e with
    | .func f => (gathered sets f.body).toList
    | _ => []) ss).toList.eraseDups
  -- In all places, and in one of them.
  inside.flatMap fun e =>
    let n := (gathered (fun f => if f == e then [()] else []) ss).size
    (fun _ => .expr e :: mapped (fun f => if f == e then zero else f) ss) :: if n < 2 then [] else (List.range n).map fun k _ =>
      .expr e :: ((ss.mapM (nthVisit e zero k).inStmt).run 0).1

mutual
/-- What is evaluated when statements run, but for what functions in them do. -/
partial def outerVisit {α : Type} (f : Expr → List α) : Visit (StateM (Array α)) where
  expr := outerExpr f
  stmt := outerStmt f
  stmts ss := ss.mapM (outerStmt f)
  target := outerExpr f
partial def outerStmt {α : Type} (f : Expr → List α) (s : Stmt) : StateM (Array α) Stmt := match s with
  | .func _ | .class_ _ => pure s
  | s => (outerVisit f).inStmt s
partial def outerExpr {α : Type} (f : Expr → List α) (e : Expr) : StateM (Array α) Expr := do
  modify fun (a : Array α) => a ++ f e
  match e with
  | .func _ | .class_ _ => return e
  | e => (outerVisit f).inExpr e
end

/-- Variables of the script that start together with another one: `n=late=0`. Those that only functions give a value can be asked for at any time then, and for the others
it's shorter. -/
def startTogether (scopes : Scopes) (ss : Script) : List Made :=
  let outer {α : Type} (f : Expr → List α) : List α := ((ss.mapM (outerStmt f)).run #[]).2.toList
  let set : NameSet := .ofList <| outer fun
    | .assign _ p _ => patternNames p
    | .update _ _ (.name x) => [x]
    | _ => []
  let late := scopes.order.toList.filter fun x => (scopes.variables[x]?.any fun v => v.scope == 0) && !set.contains x
  -- The constants that variables start with.
  let starts := (outer fun e => match e with
    | .assign none (.target (.name x)) v => if isConstant v then [(x, v, e)] else []
    | _ => []).eraseDups
  let set (x : String) (v : Expr) : Expr := .assign none (.target (.name x)) v
  (late.map fun x _ => .expr (set x zero) :: ss) ++ (late ++ starts.map (·.1)).eraseDups.flatMap fun x =>
    (starts.filter (·.1 != x)).map fun (y, v, e) _ => mapped (fun f =>
      if f == e then set y (set x v) else if starts.any fun (z, _, e) => z == x && e == f then zero else f) ss

mutual
/-- Every function of a script changed, those inside of others first. -/
partial def funcsVisit (g : Func → Func) : Visit Id where
  expr e := match (funcsVisit g).inExpr e with
    | .func f => .func (g f)
    | e => e
  stmt := funcsStmt g
  stmts ss := ss.map (funcsStmt g)
  target e := (funcsVisit g).inExpr e
partial def funcsStmt (g : Func → Func) (s : Stmt) : Stmt := match (funcsVisit g).inStmt s with
  | .func f => .func (g f)
  | s => s
end

/-- The variables of a function as those of the script. That works where the function isn't called while it runs. -/
def variablesOutside (ss : Script) : List Made :=
  let declared (f : Func) : List Slot := match f.body with
    | .decl .var ds :: _ => if ds.all (· matches .slot (.target (.name _)) none) then ds else []
    | _ => []
  let all := (gathered (fun | .func f => [declared f] | _ => []) ss).toList ++ ss.map fun | .func f => declared f | _ => []
  (all.filter (!·.isEmpty)).eraseDups.map fun ds _ =>
    .decl .var ds :: ss.map (funcsStmt fun f => if declared f == ds then { f with body := f.body.tail } else f)

/-- A list that has one element at most, as that element: what is done with each is done with it. An empty one is nothing. -/
def listsAsVariables (scopes : Scopes) (ss : Script) : List Made :=
  let asked := (gathered (fun
    | .call (.member (.name y) _ (.name "push")) _ [.expr _] | .member (.name y) _ (.computed (.num 0)) => [y]
    | _ => []) ss).toList.eraseDups
  (asked.filter scopes.variables.contains).flatMap fun x => [zero, .undefined].map fun nothing _ => mapped (fun e => match e with
    | .call (.member (.name y) _ (.name m)) _ [.expr a] =>
      if x != y then e else if m == "push" then .assign none (.target (.name x)) a else if m == "map" || m == "forEach" then .call a false [.expr (.name x)] else e
    | .member (.name y) _ (.computed (.num 0)) => if x == y then .name x else e
    | .assign op (.target (.member (.name y) _ (.computed (.num 0)))) v => if x == y then .assign op (.target (.name x)) v else e
    | .assign none (.target (.name y)) (.array []) => if x == y then .assign none (.target (.name x)) nothing else e
    | .assign none (.target (.name y)) (.array [.expr a]) => if x == y then .assign none (.target (.name x)) a else e
    | e => e) ss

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

/-- Objects that are made with `new` from a class or a function that only fills them, as objects. Each with the name of the class. -/
def constructorsAsFunctions (ss : Script) : List (String × Made) :=
  let make (x : String) (f : Func) (remove : Stmt → Bool) : Option (String × Made) := do
    let o ← madeBy f
    let others := (gathered (fun | .name y => if x == y then [()] else [] | _ => []) ss).size
    let uses := (gathered (fun | .new (.name y) _ => if x == y then [()] else [] | _ => []) ss).size
    guard (others == uses && uses > 0)
    let g : Func := { f with arrow := true, name := none, body := [.return_ (some o)] }
    return (x, ·) fun _ => withVariables [("%" ++ x, some (.func g))] (mapped (fun | .new (.name y) as => if x == y then .call (.name ("%" ++ x)) false as else .new (.name y) as | e => e) (ss.filter fun s => !remove s))
  ss.filterMap fun s => match s with
    | .class_ c =>
      match c.name, c.extends_, c.elements with
      | some x, none, [.method false (.name "constructor") .method f] => make x f fun | .class_ c => c.name == some x | _ => false
      | some x, none, [] => make x { name := none, arrow := false, async := false, generator := false, params := [], rest := none, body := [] } fun | .class_ c => c.name == some x | _ => false
      | _, _, _ => none
    | .func f => f.name.bind fun x => make x f fun | .func f => f.name == some x | _ => false
    | _ => none

/-- The names that only the inside of a class can use. -/
def hiddenOf (c : Class) : List String := (c.elements.filterMap fun
  | .method _ (.hidden x) .. | .field _ (.hidden x) _ => some x
  | _ => none).eraseDups

/-- Hidden properties as others with names that nobody else uses. Where there are fields without a value, these go. -/
def plainly (xs : List String) (ss : Script) : Script :=
  let plain : Key → Key := fun
    | .hidden x => if xs.contains x then .name ("%#" ++ x) else .hidden x
    | k => k
  let elements (c : Class) : Class := { c with elements := c.elements.filterMap fun
    | .field false (.hidden x) none => if xs.contains x then none else some (.field false (.hidden x) none)
    | .field s k init => some (.field s (plain k) init)
    | .method s k kind f => some (.method s (plain k) kind f)
    | e => some e }
  let ss := mapped (fun
    | .member o opt k => .member o opt (plain k)
    | .assign op (.target (.member o opt k)) v => .assign op (.target (.member o opt (plain k))) v
    | e => e) ss
  ss.map (classesStmt elements)

/-- Whether an expression of the script asks if an object has a hidden property. -/
def asksForHidden (ss : Script) : Bool := !(gathered (fun | .hasPrivate .. => [()] | _ => []) ss).isEmpty

/-- Hidden properties as others. -/
def withoutHidden (ss : Script) : List Made :=
  if asksForHidden ss then [] else
  let classes := classesIn ss ++ (gathered (fun | .class_ c => [c] | _ => []) ss).toList
  (classes.map hiddenOf).filterMap fun xs => if xs.isEmpty then none else some fun _ => plainly xs ss

/-- What a class gives to its objects in fields is given to them in its constructor. -/
def fieldsInside (c : Class) : Class :=
  if c.extends_.isSome then c else
  let sets := c.elements.filterMap fun
    | .field false (.name k) v => some (Stmt.expr (.assign none (.target (.member .this false (.name k))) (v.getD .undefined)))
    | _ => none
  let others := c.elements.filter fun | .field false (.name _) _ => false | _ => true
  let isConstructor : ClassElement → Bool := fun | .method false (.name "constructor") .method _ => true | _ => false
  let others := if others.any isConstructor then others else
    .method false (.name "constructor") .method { name := none, arrow := false, async := false, generator := false, params := [], rest := none, body := [] } :: others
  { c with elements := others.map fun
      | .method false (.name "constructor") .method f => .method false (.name "constructor") .method { f with body := sets ++ f.body }
      | e => e }

/-- A class that is gone: what `new` made is an object, and the methods are functions. Nearly each of these steps alone makes a script longer. -/
def classesAsFunctions (ss : Script) : List Made :=
  let isHidden := asksForHidden ss
  let functions := ss.filterMap fun | .func f => f.name | _ => none
  ((classesIn ss).filterMap (·.name) ++ functions).filterMap fun x =>
    let c := (classesIn ss).find? (·.name == some x)
    if isHidden || (gathered (fun | .new (.name y) _ => if x == y then [()] else [] | _ => []) ss).isEmpty then none else some fun _ =>
    let ss := match c with
      | some c => (plainly (hiddenOf c) ss).map (classesStmt fun c => if c.name == some x then fieldsInside c else c)
      | none => ss
    -- One after the other, as each of them changes the script.
    let keys : List String := match (classesIn ss).find? (·.name == some x) with
      | some c => c.elements.filterMap fun
        | .method false (.name k) _ _ => if k == "constructor" then none else some k
        | _ => none
      | none => (gathered (fun
        | .assign none (.target (.member (.member (.name y) _ (.name "prototype")) _ (.name k))) (.func _) => if x == y then [k] else []
        | _ => []) ss).toList
    let ss := keys.eraseDups.foldl (fun ss k =>
      let ss := (resolve ss).1
      match (methodsAsFunctions ss ++ gettersAsFunctions ss).find? (·.1 == k) with
      | some (_, made) => made ()
      | none => ss) ss
    let ss := (resolve ss).1
    let ss := (ss.map fun | .expr e => headed ((partsOf e).filter (· != zero)) | s => [s]).flatten
    match (constructorsAsFunctions ss).find? (·.1 == x) with
    | some (_, made) => made ()
    | none => ss

/-- Errors of which only the message is asked, as their messages. -/
def errorsAsMessages (ss : Script) : List Made :=
  let isError (x : String) : Bool := ["Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError"].contains x
  let isMade : Expr → Bool
    | .call (.name x) _ [.expr _] | .new (.name x) [.expr _] => isError x
    | _ => false
  if (gathered (fun e => if isMade e then [()] else []) ss).isEmpty then [] else
  [fun _ => mapped (fun e => match e with
    | .call (.name _) _ [.expr m] | .new (.name _) [.expr m] => if isMade e then m else e
    | .member e' _ (.name "message") => e'
    | e => e) ss]

/-- The results of a rule, each with its name and its number. -/
def byRule (name : String) (out : List Made) : Array Variant := (out.zipIdx.map fun (made, i) => (.rule s!"{name} {i}", made)).toArray

/-- All changes that touch more than one place. -/
def wideVariants (c : Ctx) (scopes : Scopes) (ss : Script) : Array Variant :=
  byRule "rotation" (rotations c ss) ++ byRule "outline" (outlined ss) ++ byRule "outline with" (outlinedWith scopes ss) ++ byRule "step" (stepped ss) ++
    byRule "reroute" (rerouted c ss) ++ byRule "constructor" ((constructorsAsFunctions ss).map (·.2)) ++
    byRule "method" ((methodsAsFunctions ss).map (·.2)) ++ byRule "getter" ((gettersAsFunctions ss).map (·.2)) ++ byRule "class" (classesAsFunctions ss) ++
    byRule "hidden" (withoutHidden ss) ++ byRule "array" (arraysAsVariables c scopes ss) ++ byRule "list" (listsAsVariables scopes ss) ++ byRule "outside" (variablesOutside ss) ++ byRule "start" (setAtStart scopes ss) ++ byRule "together" (if c.lib.loose then startTogether scopes ss else []) ++
    byRule "property" (propertiesAsVariables ss) ++ byRule "entry" (entriesAsVariables c ss) ++ byRule "parameter" (parameterless c ss) ++ byRule "spread" (spread c ss) ++ byRule "dissolve" (dissolved c scopes ss) ++
    byRule "unwrap" (unwrapped ss) ++ byRule "errors" (errorsAsMessages ss) ++ byRule "share" (shared c ss) ++ byRule "merge" (mergedVariables ss scopes) ++ byRule "recall" (recalled c ss)

/-- Changes that are wrong nearly always. -/
def lateVariants (scopes : Scopes) (ss : Script) : Array Variant := byRule "reuse" (reused scopes ss)

/-- All changes in one place. -/
def narrowVariants (ss : Script) : Array Variant := ((varyStmts (·) ss).run #[]).2

end Minify.Search
