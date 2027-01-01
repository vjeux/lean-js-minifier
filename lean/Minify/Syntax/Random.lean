import Minify.Syntax.Tree

/-!
# Random views

To test the printer with what nobody writes: every operator in every place of another one, in the head of a `for`, behind an arrow, at the start of a statement (spec 050 FR3, FR4).
A view made here is one that reading gives: no empty sequence, no `?.` outside of a chain.
-/

namespace Minify.Syntax.Random

abbrev Gen := StateM UInt64

/-- A number below `n` (xorshift). -/
def below (n : Nat) : Gen Nat := modifyGet fun (s : UInt64) =>
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  ((s >>> 11).toNat % n, s)

def flag : Gen Bool := return (← below 2) == 0

/-- Something, or nothing. -/
def maybe {α : Type} (g : Gen α) : Gen (Option α) := do if ← flag then return none else return some (← g)

def oneOf {α : Type} [Inhabited α] (as : List α) : Gen α := return as[← below as.length]!

def listOf {α : Type} (least most : Nat) (g : Gen α) : Gen (List α) := do (List.range (least + (← below (most + 1 - least)))).mapM fun _ => g

def names : List String := ["a", "b", "c", "let", "async", "of", "get", "set", "static", "é", "$", "instanceofx"]

def binaryOps : List BinaryOp := [.exp, .mul, .div, .rem, .add, .sub, .shl, .sar, .shr, .lt, .gt, .le, .ge, .instanceOf, .isIn, .eq, .ne, .same, .notSame, .bitAnd, .bitXor, .bitOr, .and, .or, .coalesce]

def assignOps : List (Option BinaryOp) := [none, none, none, some .mul, some .div, some .rem, some .add, some .sub, some .shl, some .sar, some .shr, some .bitAnd, some .bitXor, some .bitOr, some .exp, some .and,
  some .or, some .coalesce]

def leaf : Gen Expr := do
  match ← below 12 with
  | 0 => return .num (← oneOf [0, 1, 1000, 0.5, 1.5, 1e21, 0.001, 255])
  | 1 => return .str (Source.ofString (← oneOf ["", "a", "it's", "\"", "\n", "${", "`", "\\", "</script>", "use strict"]))
  | 2 => return .regex (Source.ofString (← oneOf ["/a/", "/[/]/g", "/script>/"]))
  | 3 => return .this
  | 4 => return .null
  | 5 => return .bool true
  | 6 => return .big 12
  | _ => return .name (← oneOf names)

mutual

partial def expr (n : Nat) : Gen Expr := do
  if n == 0 then return ← leaf
  let n := n - 1
  match ← below 22 with
  | 0 | 1 | 2 | 3 | 4 => return .binary (← oneOf binaryOps) (← expr n) (← expr n)
  | 5 | 6 => return .unary (← oneOf [.delete, .void, .typeof, .plus, .minus, .bitNot, .not]) (← expr n)
  | 7 => return .update ((← below 2) == 0) ((← below 2) == 0) (← place n)
  | 8 => return .cond (← expr n) (← expr n) (← expr n)
  | 9 => return .seq (← listOf 2 3 (expr n))
  | 10 => match ← oneOf assignOps with
    | none => return .assign none (← pattern n) (← expr n)
    | op => return .assign op (.target (← place n)) (← expr n)
  | 11 => return .member (← expr n) false (← key n)
  | 12 => return .call (← expr n) false (← items n)
  | 13 => return .new (← expr n) (← items n)
  | 14 => return .array (← elements n)
  | 15 => return .object (← listOf 0 2 (property n))
  | 16 => return .func (← func n true)
  | 17 => return .func (← func n false)
  | 18 => return .template (← listOf 2 2 text) [← expr n]
  | 19 => return .chain (← chain n)
  | 20 => return .tagged (← expr n) (← listOf 2 2 text) [← expr n]
  | _ => return .class_ ⟨none, ← maybe (expr n), ← listOf 0 2 (classElement n)⟩

partial def text : Gen Units := return Source.ofString (← oneOf ["", "a", " b ", "'"])

partial def place (n : Nat) : Gen Expr := do
  if n == 0 || (← below 2) == 0 then return .name (← oneOf names) else return .member (← expr (n - 1)) false (← key (n - 1))

partial def key (n : Nat) : Gen Key := do
  match ← below 4 with
  | 0 => return .computed (← expr n)
  | _ => return .name (← oneOf ["a", "b", "if", "get", "é"])

partial def items (n : Nat) : Gen (List Item) := listOf 0 2 do if (← below 5) == 0 then return .spread (← expr n) else return .expr (← expr n)

partial def elements (n : Nat) : Gen (List Item) := listOf 0 3 do
  match ← below 5 with
  | 0 => return .hole
  | 1 => return .spread (← expr n)
  | _ => return .expr (← expr n)

partial def property (n : Nat) : Gen Property := do
  match ← below 6 with
  | 0 => let x ← oneOf ["a", "b", "c"]; return .value (.name x) (.name x)
  | 1 => return .spread (← expr n)
  | 2 => return .method (← key n) .method (← method n)
  | 3 => return .method (← key n) .get { ← method n with async := false, generator := false, params := [] }
  | _ => return .value (.name (← oneOf ["a", "b", "0", "12", "-1", "a b", "class"])) (← expr n)

partial def method (n : Nat) : Gen Func := do
  return { name := none, arrow := false, async := (← below 4) == 0, generator := (← below 4) == 0, params := ← params n, rest := none, body := ← body n }

partial def classElement (n : Nat) : Gen ClassElement := do
  let s := (← below 2) == 0
  match ← below 4 with
  | 0 => return .block (← listOf 0 1 (plain n))
  | 1 => return .method s (.name (← oneOf ["a", "get", "b"])) .method (← method n)
  | _ => return .field s (.name (← oneOf ["a", "get", "static", "b"])) (← maybe (expr n))

partial def params (n : Nat) : Gen (List Slot) := do
  (["a", "b"].take (← below 3)).mapM fun x => return .slot (.target (.name x)) (← maybe (expr n))

partial def func (n : Nat) (arrow : Bool) : Gen Func := do
  let body ← if arrow && (← below 2) == 0 then pure [.return_ (some (← expr n))] else body n
  return { name := (← oneOf [none, some "f"]).filter fun _ => !arrow, arrow, async := false, generator := !arrow && (← below 4) == 0, params := ← params n, rest := none, body }

/-- A body doesn't begin with what would be a directive when it is read again. -/
partial def body (n : Nat) : Gen (List Stmt) := do return (← listOf 0 2 (stmt (n - 1)))

partial def pattern (n : Nat) : Gen Pattern := do
  if n == 0 then return .target (← place 0)
  match ← below 6 with
  | 0 =>
    return .object (← listOf 0 2 (do
      let x ← oneOf ["a", "b"]
      let init ← maybe (expr (n - 1))
      if (← below 2) == 0 then return .mk (.name x) (.target (.name x)) init else return .mk (.name x) (← pattern (n - 1)) init)) none
  | 1 =>
    let rest ← maybe (pattern (n - 1))
    return .array (← listOf 0 2 (do if (← below 4) == 0 then return .hole else return .slot (← pattern (n - 1)) (← maybe (expr (n - 1))))) rest
  | _ => return .target (← place n)

partial def chain (n : Nat) : Gen Expr := do
  let mut e := Expr.null
  if ← flag then e := .member (← expr n) true (← key n) else e := .call (← expr n) true (← items n)
  for _ in [0:← below 3] do
    let opt := (← below 3) == 0
    if ← flag then e := .member e opt (← key n) else e := .call e opt (← items n)
  return e

/-- A statement that can stand everywhere. -/
partial def plain (n : Nat) : Gen Stmt := do
  match ← below 14 with
  | 0 => return .empty
  | 1 => return .block (← listOf 0 2 (stmt (n - 1)))
  | 2 | 3 => return .if_ (← expr (n - 1)) (← inner (n - 1)) (← maybe (inner (n - 1)))
  | 4 =>
    let start ← match ← below 3 with
      | 0 => pure none
      | 1 => pure (some (.expr (← expr n)))
      | _ => pure (some (.decl .var (← listOf 1 2 (slot n))))
    return .for_ start (← maybe (expr (n - 1))) (← maybe (expr (n - 1))) (← inner (n - 1))
  | 5 => return .while_ (← expr (n - 1)) (← inner (n - 1))
  | 6 => return .doWhile (← inner (n - 1)) (← expr (n - 1))
  | 7 => return .forIn (← forStart n) (← expr (n - 1)) (← inner (n - 1))
  | 8 => return .forOf false (← forStart n) (← expr (n - 1)) (← inner (n - 1))
  | 9 => return .throw (← expr n)
  | 10 => return .labelled "l" (← inner (n - 1))
  | _ => return .expr (← expr n)

/-- An inner statement with an `if` that would take the `else` of the outer one is a block. -/
partial def inner (n : Nat) : Gen Stmt := do
  let s ← plain n
  return if endsOpen s then .block [s] else s
where
  endsOpen : Stmt → Bool
    | .if_ .. => true
    | .for_ _ _ _ s | .forIn _ _ s | .forOf _ _ _ s | .while_ _ s | .labelled _ s => endsOpen s
    | _ => false

partial def slot (n : Nat) : Gen Slot := return .slot (.target (.name (← oneOf ["a", "b", "c"]))) (← maybe (expr (n - 1)))

partial def forStart (n : Nat) : Gen ForStart := do
  if (← below 2) == 0 then return .decl (← oneOf [.var, .const]) (.target (.name "a")) none else return .assign (← pattern (n - 1))

partial def stmt (n : Nat) : Gen Stmt := do
  match ← below 6 with
  | 0 => return .decl .var (← listOf 1 2 (slot n))
  | 1 => return .func { ← func n false with name := some "f" }
  | _ => plain n

end

/-- A script with the number `seed`. -/
def script (seed : Nat) : Script := ((listOf 1 3 (stmt 3)).run (seed.toUInt64 * 0x9E3779B97F4A7C15 + 1)).1

end Minify.Syntax.Random
