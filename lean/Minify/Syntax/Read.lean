import Minify.Syntax.Literals
import Minify.Syntax.Parse

/-!
# Reading a tree of the grammar into the view

Every alternative of ES2026 with Annex B has its case (spec 050 FR2). The ones that only hand on to one other nonterminal have none: they are gone through. An alternative that
isn't known is an error that names it, and the script is left alone.
-/

namespace Minify.Syntax

open Ecma

namespace Read

/-- What is read, or which node can't be. -/
abbrev R := Except String

/-- The name of an alternative as a text. -/
def altText (alt : Name) : String := go 64 alt []
where
  go : Nat → Nat → List Char → String
    | 0, _, cs => .ofList cs
    | n + 1, a, cs => if a == 0 then .ofList cs else go n (a / 256) (Char.ofNat (a % 256) :: cs)

def unknown {α : Type} (what : String) : ParseNode → R α
  | .node _ alt _ _ x _ _ _ => .error s!"{what}: {altText alt} at {x}"
  | .term x _ => .error s!"{what}: a token at {x}"
  | .absent => .error s!"{what}: nothing"

def need {α : Type} (what : String) (n : ParseNode) : Option α → R α
  | some a => .ok a
  | none => unknown what n

/-- The items of a left-recursive list: a node whose alternative is `first` ends it. -/
partial def listOf (nt : Name) (n : ParseNode) (acc : List ParseNode := []) : List ParseNode :=
  if !Nat.beq n.nonterminal nt then n :: acc
  else match n.kids with
    | [k] => k :: acc
    | k :: ks => listOf nt k (ks.filter isNode ++ acc)
    | [] => acc
where
  isNode : ParseNode → Bool
    | .node .. => true
    | _ => false

/-- How many commas an |Elision| has. -/
partial def holes : ParseNode → Nat
  | .node _ _ _ _ _ _ [_] _ => 1
  | .node _ _ _ _ _ _ (k :: _) _ => holes k + 1
  | _ => 0

/-- The first node on the way down that isn't just handed on, as long as `stop` doesn't hold. -/
partial def down (stop : Name → Bool) : ParseNode → ParseNode
  | n@(.node _ alt _ _ _ _ [k] _) => if stop (ParseNode.lhs 8 alt) then n else match k with
    | .node .. => down stop k
    | _ => n
  | n => n

section
variable (src : Array Nat)

def textOf (n : ParseNode) : List Nat := (src.extract n.start n.stop).toList

def nameIn (n : ParseNode) : R String := need "a name" n (nameOf (textOf src n))

/-- The words that are no names of variables (§12.7.2), but for those that some code may use. With an escape in them the grammar lets them through. -/
def reservedWords : List String := ["break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum", "export", "extends", "false",
  "finally", "for", "function", "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while", "with"]

/-- The name of a variable or of a label. -/
def variableIn (n : ParseNode) : R String := do
  let x ← nameIn src n
  if reservedWords.contains x then .error s!"no program: {x} is no name of a variable" else return x

/-- A String literal as a String that names something, where it has no half of a surrogate pair. -/
def stringIn (n : ParseNode) : R Units := need "a String" n (unescaped false ((textOf src n).drop 1).dropLast)

def nameOfUnits? (us : Units) : Option String := let s := Source.toText us; if Source.ofString s == us then some s else none

/-- A String literal that is the first statement of a body, if the node is nothing else. -/
def directive? (n : ParseNode) : Option Units :=
  match n.nonterminal with
  | n%"StatementListItem" =>
    let e := down (fun nt => Nat.beq nt n%"ExpressionStatement") n
    if Nat.beq e.nonterminal n%"ExpressionStatement" then
      let s := down (fun nt => Nat.beq nt n%"StringLiteral") (e.kids.headD .absent)
      if Nat.beq s.nonterminal n%"StringLiteral" then some (textOf src s) else none
    else none
  | _ => none

def binaryOps : List (Name × BinaryOp) := [
  (n%"ExponentiationExpression.2", .exp), (n%"AdditiveExpression.2", .add), (n%"AdditiveExpression.3", .sub),
  (n%"ShiftExpression.2", .shl), (n%"ShiftExpression.3", .sar), (n%"ShiftExpression.4", .shr),
  (n%"RelationalExpression.2", .lt), (n%"RelationalExpression.3", .gt), (n%"RelationalExpression.4", .le), (n%"RelationalExpression.5", .ge),
  (n%"RelationalExpression.6", .instanceOf), (n%"RelationalExpression.7", .isIn),
  (n%"EqualityExpression.2", .eq), (n%"EqualityExpression.3", .ne), (n%"EqualityExpression.4", .same), (n%"EqualityExpression.5", .notSame),
  (n%"BitwiseANDExpression.2", .bitAnd), (n%"BitwiseXORExpression.2", .bitXor), (n%"BitwiseORExpression.2", .bitOr),
  (n%"LogicalANDExpression.2", .and), (n%"LogicalORExpression.2", .or), (n%"CoalesceExpression.1", .coalesce)]

def unaryOps : List (Name × UnaryOp) := [
  (n%"UnaryExpression.2", .delete), (n%"UnaryExpression.3", .void), (n%"UnaryExpression.4", .typeof), (n%"UnaryExpression.5", .plus),
  (n%"UnaryExpression.6", .minus), (n%"UnaryExpression.7", .bitNot), (n%"UnaryExpression.8", .not)]

def assignOps : List (Name × BinaryOp) := [
  (n%"AssignmentOperator.1", .mul), (n%"AssignmentOperator.2", .div), (n%"AssignmentOperator.3", .rem), (n%"AssignmentOperator.4", .add), (n%"AssignmentOperator.5", .sub),
  (n%"AssignmentOperator.6", .shl), (n%"AssignmentOperator.7", .sar), (n%"AssignmentOperator.8", .shr), (n%"AssignmentOperator.9", .bitAnd),
  (n%"AssignmentOperator.10", .bitXor), (n%"AssignmentOperator.11", .bitOr), (n%"AssignmentOperator.12", .exp)]

/-- Whether an expression is a function or a class without a name, which an assignment to a name would give one. -/
def isNameless : Expr → Bool
  | .func f => f.name.isNone
  | .class_ c => c.name.isNone
  | _ => false

mutual

/-- An expression, of any nonterminal from |Expression| down to |PrimaryExpression|. -/
partial def expr (n : ParseNode) : R Expr := do
  let .node _ alt _ _ _ _ ks cs := n | unknown "an expression" n
  match ParseNode.lhs 8 alt, ks with
  | n%"NullLiteral", _ => return .null
  | n%"BooleanLiteral", _ => return .bool (n.stop - n.start == 4)
  | n%"NumericLiteral", _ => need "a number" n (numberOf (textOf src n))
  | n%"StringLiteral", _ => return .str (← stringIn src n)
  | n%"RegularExpressionLiteral", _ => return .regex (textOf src n)
  | n%"IdentifierReference", _ => return .name (← variableIn src n)
  | n%"CoverParenthesizedExpressionAndArrowParameterList", _ =>
    match cs with
    | [c] => match c.kids with
      | [_, e, _] => expr e
      | _ => unknown "an expression" n
    | _ => unknown "an expression" n
  | n%"CoverCallExpressionAndAsyncArrowHead", _ =>
    match cs with
    | [c] => expr c
    | _ => unknown "an expression" n
  | _, _ =>
  if let some (_, op) := binaryOps.find? (Nat.beq alt ·.1) then
    let [a, _, b] := ks | unknown "an operator" n
    return .binary op (← expr a) (← expr b)
  if let some (_, op) := unaryOps.find? (Nat.beq alt ·.1) then
    let [_, e] := ks | unknown "an operator" n
    return .unary op (← expr e)
  match alt, ks with
  | n%"PrimaryExpression.1", _ => return .this
  | n%"ArrayLiteral.1", [_, e, _] => return .array (.replicate (holes e) .hole)
  | n%"ArrayLiteral.2", [_, es, _] => return .array (← elements es)
  | n%"ArrayLiteral.3", [_, es, _, e, _] => return .array ((← elements es) ++ .replicate (holes e) .hole)
  | n%"ObjectLiteral.1", _ => return .object []
  | n%"ObjectLiteral.2", _ :: ps :: _ | n%"ObjectLiteral.3", _ :: ps :: _ => return .object (← (listOf n%"PropertyDefinitionList" ps).mapM property)
  | n%"TemplateLiteral.1", [t] =>
    -- Without expressions it is a String.
    return .str (← need "a template" n (unescaped true (rawText ((textOf src t).drop 1).dropLast)))
  | n%"SubstitutionTemplate.1", _ =>
    let (raws, es) ← template n
    return .template (← raws.mapM fun t => need "a template" n (unescaped true t)) es
  | n%"MemberExpression.4", [f, t] | n%"CallExpression.7", [f, t] =>
    let (raws, es) ← template t
    return .tagged (← expr f) raws es
  | n%"MemberExpression.2", [o, _, k, _] | n%"CallExpression.5", [o, _, k, _] => return .member (← expr o) false (.computed (← expr k))
  | n%"MemberExpression.3", [o, _, k] | n%"CallExpression.6", [o, _, k] => return .member (← expr o) false (.name (← nameIn src k))
  | n%"MemberExpression.8", [o, _, k] | n%"CallExpression.8", [o, _, k] => return .member (← expr o) false (.hidden (← hiddenName k))
  | n%"MemberExpression.7", [_, f, as] => return .new (← expr f) (← arguments as)
  | n%"NewExpression.2", [_, f] => return .new (← expr f) []
  | n%"SuperProperty.1", [_, _, k, _] => return .member .super false (.computed (← expr k))
  | n%"SuperProperty.2", [_, _, k] => return .member .super false (.name (← nameIn src k))
  | n%"SuperCall.1", [_, as] => return .call .super false (← arguments as)
  | n%"ImportCall.1", _ :: _ :: e :: _ => return .call .import false [.expr (← expr e)]
  | n%"ImportCall.2", _ :: _ :: e :: _ :: o :: _ => return .call .import false [.expr (← expr e), .expr (← expr o)]
  | n%"CallExpression.4", [f, as] | n%"CallMemberExpression.1", [f, as] => return .call (← expr f) false (← arguments as)
  | n%"OptionalExpression.1", _ | n%"OptionalExpression.2", _ | n%"OptionalExpression.3", _ => return .chain (← chained n)
  | n%"NewTarget.1", _ => return .newTarget
  | n%"ImportMeta.1", _ => return .importMeta
  | n%"UpdateExpression.2", [e, _] => return .update false true (← expr e)
  | n%"UpdateExpression.3", [e, _] => return .update false false (← expr e)
  | n%"UpdateExpression.4", [_, e] => return .update true true (← expr e)
  | n%"UpdateExpression.5", [_, e] => return .update true false (← expr e)
  | n%"AwaitExpression.1", [_, e] => return .await (← expr e)
  | n%"MultiplicativeExpression.2", [a, op, b] =>
    let op := match op.alt with
      | n%"MultiplicativeOperator.1" => BinaryOp.mul
      | n%"MultiplicativeOperator.2" => .div
      | _ => .rem
    return .binary op (← expr a) (← expr b)
  | n%"RelationalExpression.8", [x, _, e] => return .hasPrivate (← hiddenName x) (← expr e)
  | n%"ConditionalExpression.2", [c, _, a, _, b] => return .cond (← expr c) (← expr a) (← expr b)
  | n%"AssignmentExpression.5", [t, _, e] =>
    let value ← expr e
    let isWrapped := Nat.beq (down (fun _ => false) t).nonterminal n%"CoverParenthesizedExpressionAndArrowParameterList"
    let to ← assigned t
    return match to with
      | .target (.name x) => if isWrapped && isNameless value then .assign none (.target (.seq [.name x])) value else .assign none to value
      | to => .assign none to value
  | n%"AssignmentExpression.6", [t, op, e] =>
    let some (_, op) := assignOps.find? (Nat.beq op.alt ·.1) | unknown "an operator" op
    return .assign (some op) (← assigned t) (← expr e)
  | n%"AssignmentExpression.7", [t, _, e] => return .assign (some .and) (← assigned t) (← expr e)
  | n%"AssignmentExpression.8", [t, _, e] => return .assign (some .or) (← assigned t) (← expr e)
  | n%"AssignmentExpression.9", [t, _, e] => return .assign (some .coalesce) (← assigned t) (← expr e)
  | n%"Expression.2", [a, _, b] =>
    let b ← expr b
    return match ← expr a with
      | .seq (x :: y :: es) => if Nat.beq a.alt n%"Expression.2" then .seq (x :: y :: es ++ [b]) else .seq [.seq (x :: y :: es), b]
      | a => .seq [a, b]
  | n%"YieldExpression.1", _ => return .yield none
  | n%"YieldExpression.2", [_, e] => return .yield (some (← expr e))
  | n%"YieldExpression.3", [_, _, e] => return .yieldAll (← expr e)
  | n%"ArrowFunction.1", [ps, _, b] =>
    let (params, rest) ← arrowParams ps
    return .func { name := none, arrow := true, async := false, generator := false, params, rest, body := ← concise b }
  | n%"AsyncArrowFunction.1", [_, x, _, b] =>
    return .func { name := none, arrow := true, async := true, generator := false, params := [.slot (.target (.name (← variableIn src x))) none], rest := none, body := ← concise b }
  | n%"AsyncArrowFunction.2", [h, _, b] =>
    let [c] := h.covers | unknown "an arrow function" n
    let [_, ps] := c.kids | unknown "an arrow function" n
    let (params, rest) ← arrowParams ps
    return .func { name := none, arrow := true, async := true, generator := false, params, rest, body := ← concise b }
  | n%"FunctionExpression.1", _ | n%"GeneratorExpression.1", _ | n%"AsyncFunctionExpression.1", _ | n%"AsyncGeneratorExpression.1", _ => return .func (← function n)
  | n%"ClassExpression.1", [_, x, t] => return .class_ (← classOf x t)
  | _, [k] => match k with
    | .node .. => expr k
    | _ => unknown "an expression" n
  | _, _ => unknown "an expression" n

partial def hiddenName (n : ParseNode) : R String := need "a private name" n (nameOf ((textOf src n).drop 1))

/-- The raw texts and the expressions of a template. -/
partial def template (n : ParseNode) : R (List Units × List Expr) := do
  let strip (n : ParseNode) (k : Nat) : Units := rawText (((textOf src n).drop 1).reverse.drop k).reverse
  match n.alt, n.kids with
  | n%"TemplateLiteral.1", [t] => return ([strip t 1], [])
  | n%"TemplateLiteral.2", [t] => template t
  | n%"SubstitutionTemplate.1", [h, e, ss] =>
    let (ts, es) ← spans ss
    return (strip h 2 :: ts, (← expr e) :: es)
  | _, _ => unknown "a template" n
where
  spans (n : ParseNode) : R (List Units × List Expr) := do
    let strip (n : ParseNode) (k : Nat) : Units := rawText (((textOf src n).drop 1).reverse.drop k).reverse
    match n.alt, n.kids with
    | n%"TemplateSpans.1", [t] => return ([strip t 1], [])
    | n%"TemplateSpans.2", [ms, t] => middles ms ([strip t 1], [])
    | _, _ => unknown "a template" n
  middles (n : ParseNode) (acc : List Units × List Expr) : R (List Units × List Expr) := do
    let strip (n : ParseNode) (k : Nat) : Units := rawText (((textOf src n).drop 1).reverse.drop k).reverse
    match n.kids with
    | [m, e] => return (strip m 2 :: acc.1, (← expr e) :: acc.2)
    | [ms, m, e] => middles ms (strip m 2 :: acc.1, (← expr e) :: acc.2)
    | _ => unknown "a template" n

/-- What is between the brackets of an array. -/
partial def elements (n : ParseNode) : R (List Item) := do
  match n.alt, n.kids with
  | n%"ElementList.1", [h, e] => return .replicate (holes h) .hole ++ [.expr (← expr e)]
  | n%"ElementList.2", [h, e] => return .replicate (holes h) .hole ++ [← spread e]
  | n%"ElementList.3", [es, _, h, e] => return (← elements es) ++ .replicate (holes h) .hole ++ [.expr (← expr e)]
  | n%"ElementList.4", [es, _, h, e] => return (← elements es) ++ .replicate (holes h) .hole ++ [← spread e]
  | _, _ => unknown "an array" n
where
  spread (n : ParseNode) : R Item := do
    let [_, e] := n.kids | unknown "an element" n
    return .spread (← expr e)

partial def arguments (n : ParseNode) : R (List Item) := do
  match n.kids with
  | _ :: as :: _ :: _ => list as
  | _ => return []
where
  list (n : ParseNode) : R (List Item) := do
    match n.alt, n.kids with
    | n%"ArgumentList.1", [e] => return [.expr (← expr e)]
    | n%"ArgumentList.2", [_, e] => return [.spread (← expr e)]
    | n%"ArgumentList.3", [as, _, e] => return (← list as) ++ [.expr (← expr e)]
    | n%"ArgumentList.4", [as, _, _, e] => return (← list as) ++ [.spread (← expr e)]
    | _, _ => unknown "an argument" n

/-- A chain with `?.`, as it goes on without what is around it. -/
partial def chained (n : ParseNode) : R Expr := do
  match n.alt, n.kids with
  | n%"OptionalExpression.1", [e, l] | n%"OptionalExpression.2", [e, l] => links (← expr e) l
  | n%"OptionalExpression.3", [e, l] => links (← chained e) l
  | _, _ => unknown "a chain" n
where
  links (e : Expr) (n : ParseNode) : R Expr := do
    match n.alt, n.kids with
    | n%"OptionalChain.1", [_, as] => return .call e true (← arguments as)
    | n%"OptionalChain.2", [_, _, k, _] => return .member e true (.computed (← expr k))
    | n%"OptionalChain.3", [_, k] => return .member e true (.name (← nameIn src k))
    | n%"OptionalChain.5", [_, k] => return .member e true (.hidden (← hiddenName k))
    | n%"OptionalChain.6", [l, as] => return .call (← links e l) false (← arguments as)
    | n%"OptionalChain.7", [l, _, k, _] => return .member (← links e l) false (.computed (← expr k))
    | n%"OptionalChain.8", [l, _, k] => return .member (← links e l) false (.name (← nameIn src k))
    | n%"OptionalChain.10", [l, _, k] => return .member (← links e l) false (.hidden (← hiddenName k))
    | _, _ => unknown "a chain" n

-- Objects

/-- The name of a property in an object, a class or a pattern. -/
partial def key (n : ParseNode) : R Key := do
  let n := down (fun nt => [n%"IdentifierName", n%"StringLiteral", n%"NumericLiteral", n%"PrivateIdentifier"].any (Nat.beq nt)) n
  match n.nonterminal with
  | n%"IdentifierName" => return .name (← nameIn src n)
  | n%"PrivateIdentifier" => return .hidden (← hiddenName n)
  | n%"StringLiteral" =>
    let us ← stringIn src n
    return match nameOfUnits? us with
      | some s => .name s
      | none => .computed (.str us)
  | n%"NumericLiteral" =>
    match numberOf (textOf src n) with
    | some (.num x) => return .name (numberName x)
    | some (.big n) => return .name (toString n)
    | _ => return .name "Infinity"
  | n%"ComputedPropertyName" =>
    let [_, e, _] := n.kids | unknown "a name" n
    return .computed (← expr e)
  | _ => unknown "a name" n

partial def property (n : ParseNode) : R Property := do
  match n.alt, n.kids with
  | n%"PropertyDefinition.1", [x] =>
    let x ← variableIn src x
    -- `{__proto__}` is a property, `{__proto__: x}` the prototype.
    return .value (if x == "__proto__" then .computed (.text x) else .name x) (.name x)
  | n%"PropertyDefinition.3", [k, _, e] => return .value (← key k) (← expr e)
  | n%"PropertyDefinition.4", [m] =>
    let (k, kind, f) ← method m
    return .method k kind f
  | n%"PropertyDefinition.5", [_, e] => return .spread (← expr e)
  | _, _ => unknown "a property" n

partial def method (n : ParseNode) : R (Key × MethodKind × Func) := do
  let func (async generator : Bool) (params : List Slot × Option Pattern) (body : ParseNode) : R Func := do
    return { name := none, arrow := false, async, generator, params := params.1, rest := params.2, body := ← bodyOf body }
  match n.alt, n.kids with
  | n%"MethodDefinition.1", [k, _, ps, _, _, b, _] => return (← key k, .method, ← func false false (← params ps) b)
  | n%"MethodDefinition.5", [_, k, _, _, _, b, _] => return (← key k, .get, ← func false false ([], none) b)
  | n%"MethodDefinition.6", [_, k, _, p, _, _, b, _] => return (← key k, .set, ← func false false ([← bindingElement p], none) b)
  | n%"GeneratorMethod.1", [_, k, _, ps, _, _, b, _] => return (← key k, .method, ← func false true (← params ps) b)
  | n%"AsyncMethod.1", [_, k, _, ps, _, _, b, _] => return (← key k, .method, ← func true false (← params ps) b)
  | n%"AsyncGeneratorMethod.1", [_, _, k, _, ps, _, _, b, _] => return (← key k, .method, ← func true true (← params ps) b)
  | _, [m] => method m
  | _, _ => unknown "a method" n

partial def classOf (name tail : ParseNode) : R Class := do
  let name ← match name with
    | .absent => pure none
    | n => some <$> variableIn src n
  let [h, _, b, _] := tail.kids | unknown "a class" tail
  let extends_ ← match h.kids with
    | [_, e] => some <$> expr e
    | _ => pure none
  let elements ← match b with
    | .absent => pure []
    | b => (listOf n%"ClassElementList" (down (fun nt => Nat.beq nt n%"ClassElementList") b)).mapM element
  return { name, extends_, elements := elements.flatten }

partial def element (n : ParseNode) : R (List ClassElement) := do
  let field (static : Bool) (f : ParseNode) : R (List ClassElement) := do
    let [k, v] := f.kids | unknown "a field" f
    return [.field static (← key k) (← initializer v)]
  match n.alt, n.kids with
  | n%"ClassElement.1", [m] => let (k, kind, f) ← method m; return [.method false k kind f]
  | n%"ClassElement.2", [_, m] => let (k, kind, f) ← method m; return [.method true k kind f]
  | n%"ClassElement.3", f :: _ => field false f
  | n%"ClassElement.4", _ :: f :: _ => field true f
  | n%"ClassElement.5", [b] =>
    let [_, _, b, _] := b.kids | unknown "a class" n
    return [.block (← statements b)]
  | n%"ClassElement.6", _ => return []
  | _, _ => unknown "a class" n

-- Functions

/-- A function with a keyword, as an expression or as a declaration. -/
partial def function (n : ParseNode) : R Func := do
  let async := src[n.start]? == some 0x61
  let generator := n.kids.any fun | .term x y => y == x + 1 && src[x]? == some 0x2A | _ => false
  -- Without its tokens it has the name or nothing, the parameters and the body.
  let (name, ps, b) ← match n.kids.filter fun | .term .. => false | _ => true with
    | [.absent, ps, b] => pure (none, ps, b)
    | [x, ps, b] => pure (some (← variableIn src x), ps, b)
    | [ps, b] => pure (none, ps, b)
    | _ => unknown "a function" n
  let (params, rest) ← params ps
  return { name, arrow := false, async, generator, params, rest, body := ← bodyOf b }

partial def params (n : ParseNode) : R (List Slot × Option Pattern) := do
  match n.alt, n.kids with
  | n%"FormalParameters.1", _ => return ([], none)
  | n%"FormalParameters.2", [r] => return ([], ← restOf r)
  | n%"FormalParameters.3", [ps] | n%"FormalParameters.4", [ps, _] => return (← (listOf n%"FormalParameterList" ps).mapM bindingElement, none)
  | n%"FormalParameters.5", [ps, _, r] => return (← (listOf n%"FormalParameterList" ps).mapM bindingElement, ← restOf r)
  | _, [k] => params k
  | _, _ => unknown "parameters" n

/-- The binding behind `...`. -/
partial def restOf (n : ParseNode) : R (Option Pattern) := do
  match n.kids with
  | [_, p] => return some (← binding p)
  | [k] => restOf k
  | _ => unknown "a rest" n

partial def arrowParams (n : ParseNode) : R (List Slot × Option Pattern) := do
  match n.nonterminal, n.covers, n.kids with
  | n%"BindingIdentifier", _, _ => return ([.slot (.target (.name (← variableIn src n))) none], none)
  | _, [c], _ => arrowParams c
  | n%"ArrowFormalParameters", _, [_, ps, _] => params ps
  | _, _, [k] => arrowParams k
  | _, _, _ => unknown "parameters" n

/-- The body of an arrow function. -/
partial def concise (n : ParseNode) : R (List Stmt) := do
  match n.kids with
  | [_, b, _] => bodyOf b
  | [e] => return [.return_ (some (← expr e))]
  | _ => unknown "a body" n

/-- The body of a function or a script, which can begin with directives. -/
partial def bodyOf (n : ParseNode) : R (List Stmt) := do
  let items := itemsOf n
  let directives := (items.map (directive? src)).takeWhile Option.isSome
  return directives.filterMap (·.map .directive) ++ (← (items.drop directives.length).mapM statement)

partial def itemsOf (n : ParseNode) : List ParseNode :=
  match down (fun nt => Nat.beq nt n%"StatementList" || Nat.beq nt n%"ModuleItemList") n with
  | n@(.node _ alt ..) =>
    if Nat.beq (ParseNode.lhs 8 alt) n%"StatementList" then listOf n%"StatementList" n
    else if Nat.beq (ParseNode.lhs 8 alt) n%"ModuleItemList" then listOf n%"ModuleItemList" n
    else []
  | _ => []

-- Patterns

/-- What an assignment assigns to. -/
partial def assigned (n : ParseNode) : R Pattern := do
  match n.covers with
  | [c] => match c.nonterminal with
    | n%"AssignmentPattern" | n%"ObjectAssignmentPattern" | n%"ArrayAssignmentPattern" => pattern c
    | _ => return .target (← expr n)
  | _ => match n.nonterminal, n.kids with
    | n%"DestructuringAssignmentTarget", [k] => assigned k
    | _, _ => return .target (← expr n)

partial def initializer (n : ParseNode) : R (Option Expr) := do
  match n.kids with
  | [_, e] => return some (← expr e)
  | _ => return none

/-- A |BindingIdentifier| or a |BindingPattern|. -/
partial def binding (n : ParseNode) : R Pattern := do
  match n.nonterminal with
  | n%"BindingIdentifier" => return .target (.name (← variableIn src n))
  | _ => pattern n

/-- An element of a pattern or a parameter: a binding and its default. -/
partial def bindingElement (n : ParseNode) : R Slot := do
  match n.alt, n.kids with
  | n%"SingleNameBinding.1", [x, v] | n%"BindingElement.2", [x, v] => return .slot (← binding x) (← initializer v)
  | _, [k] => bindingElement k
  | _, _ => unknown "a parameter" n

partial def pattern (n : ParseNode) : R Pattern := do
  let props (nt : Name) (ps : ParseNode) := (listOf nt ps).mapM patternProperty
  match n.alt, n.kids with
  | n%"ObjectBindingPattern.1", _ | n%"ObjectAssignmentPattern.1", _ => return .object [] none
  | n%"ObjectBindingPattern.2", [_, r, _] | n%"ObjectAssignmentPattern.2", [_, r, _] => return .object [] (← restTarget r)
  | n%"ObjectBindingPattern.3", [_, ps, _] => return .object (← props n%"BindingPropertyList" ps) none
  | n%"ObjectAssignmentPattern.3", [_, ps, _] => return .object (← props n%"AssignmentPropertyList" ps) none
  | n%"ObjectBindingPattern.4", [_, ps, _, r, _] => return .object (← props n%"BindingPropertyList" ps) (← restTarget r)
  | n%"ObjectAssignmentPattern.4", [_, ps, _, r, _] => return .object (← props n%"AssignmentPropertyList" ps) (← restTarget r)
  | n%"ArrayBindingPattern.1", [_, h, r, _] | n%"ArrayAssignmentPattern.1", [_, h, r, _] => return .array (.replicate (holes h) .hole) (← restTarget r)
  | n%"ArrayBindingPattern.2", [_, es, _] => return .array (← slots n%"BindingElementList" es) none
  | n%"ArrayAssignmentPattern.2", [_, es, _] => return .array (← slots n%"AssignmentElementList" es) none
  | n%"ArrayBindingPattern.3", [_, es, _, h, r, _] => return .array ((← slots n%"BindingElementList" es) ++ .replicate (holes h) .hole) (← restTarget r)
  | n%"ArrayAssignmentPattern.3", [_, es, _, h, r, _] => return .array ((← slots n%"AssignmentElementList" es) ++ .replicate (holes h) .hole) (← restTarget r)
  | _, [k] => pattern k
  | _, _ => unknown "a pattern" n
where
  restTarget (n : ParseNode) : R (Option Pattern) := do
    match n.kids with
    | [_, t] => match t.nonterminal with
      | n%"DestructuringAssignmentTarget" => return some (← assigned t)
      | _ => return some (← binding t)
    | _ => return none
  slots (nt : Name) (n : ParseNode) : R (List Slot) := do
    return (← (listOf nt n).mapM fun n => do
      let [h, e] := n.kids | unknown "an element" n
      return .replicate (holes h) .hole ++ [← slotOf e]).flatten
  slotOf (n : ParseNode) : R Slot := do
    match n.alt, n.kids with
    | n%"AssignmentElement.1", [t, v] => return .slot (← assigned t) (← initializer v)
    | _, _ => bindingElement n

partial def patternProperty (n : ParseNode) : R PatternProperty := do
  match n.alt, n.kids with
  | n%"AssignmentProperty.1", [x, v] | n%"SingleNameBinding.1", [x, v] => let x ← variableIn src x; return .mk (.name x) (.target (.name x)) (← initializer v)
  | n%"BindingProperty.2", [k, _, e] => match ← bindingElement e with
    | .slot p v => return .mk (← key k) p v
    | .hole => unknown "a property" n
  | n%"AssignmentProperty.2", [k, _, e] =>
    let [t, v] := e.kids | unknown "a property" n
    return .mk (← key k) (← assigned t) (← initializer v)
  | _, [k] => patternProperty k
  | _, _ => unknown "a property" n

-- Statements

partial def statements (n : ParseNode) : R (List Stmt) := (itemsOf n).mapM statement

partial def blockOf (n : ParseNode) : R (List Stmt) := do
  let [_, b, _] := n.kids | unknown "a block" n
  statements b

partial def label (n : ParseNode) : R (Option String) := do
  match n.kids with
  | [_, l, _] => return some (← variableIn src l)
  | _ => return none

partial def given (n : ParseNode) : R (Option Expr) := do
  match n with
  | .absent => return none
  | n => return some (← expr n)

/-- The declarations of `var`, `let` and `const`. -/
partial def declarations (nt : Name) (n : ParseNode) : R (List Slot) :=
  (listOf nt n).mapM fun d => do
    let [x, v] := d.kids | unknown "a declaration" d
    return .slot (← binding x) (← initializer v)

partial def lexical (n : ParseNode) : R Stmt := do
  let [k, ds, _] := n.kids | unknown "a declaration" n
  return .decl (kindOf k) (← declarations n%"BindingList" ds)

partial def kindOf (n : ParseNode) : DeclKind := if Nat.beq n.alt n%"LetOrConst.1" then .let_ else .const

partial def statement (n : ParseNode) : R Stmt := do
  let .node _ alt _ _ _ _ ks _ := n | unknown "a statement" n
  match alt, ks with
  | n%"BlockStatement.1", [b] => return .block (← blockOf b)
  | n%"VariableStatement.1", [_, ds, _] => return .decl .var (← declarations n%"VariableDeclarationList" ds)
  | n%"LexicalDeclaration.1", _ => lexical n
  | n%"EmptyStatement.1", _ => return .empty
  | n%"ExpressionStatement.1", [e, _] => return .expr (← expr e)
  | n%"IfStatement.1", [_, _, c, _, a, _, b] | n%"IfStatement.3", [_, _, c, _, a, _, b] | n%"IfStatement.4", [_, _, c, _, a, _, b] | n%"IfStatement.5", [_, _, c, _, a, _, b] =>
    return .if_ (← expr c) (← statement a) (some (← statement b))
  | n%"IfStatement.2", [_, _, c, _, a] | n%"IfStatement.6", [_, _, c, _, a] => return .if_ (← expr c) (← statement a) none
  | n%"DoWhileStatement.1", _ :: s :: _ :: _ :: c :: _ => return .doWhile (← statement s) (← expr c)
  | n%"WhileStatement.1", [_, _, c, _, s] => return .while_ (← expr c) (← statement s)
  | n%"ForStatement.1", [_, _, a, _, b, _, c, _, s] => return .for_ ((← given a).map .expr) (← given b) (← given c) (← statement s)
  | n%"ForStatement.2", [_, _, _, ds, _, b, _, c, _, s] =>
    return .for_ (some (.decl .var (← declarations n%"VariableDeclarationList" ds))) (← given b) (← given c) (← statement s)
  | n%"ForStatement.3", [_, _, d, b, _, c, _, s] => return .for_ (some (← lexical d)) (← given b) (← given c) (← statement s)
  | n%"ForInOfStatement.1", [_, _, t, _, e, _, s] => return .forIn (.assign (← assigned t)) (← expr e) (← statement s)
  | n%"ForInOfStatement.2", [_, _, _, x, _, e, _, s] => return .forIn (.decl .var (← forBinding x) none) (← expr e) (← statement s)
  | n%"ForInOfStatement.3", [_, _, d, _, e, _, s] => return .forIn (← forDeclaration d) (← expr e) (← statement s)
  | n%"ForInOfStatement.4", [_, _, t, _, e, _, s] => return .forOf false (.assign (← assigned t)) (← expr e) (← statement s)
  | n%"ForInOfStatement.5", [_, _, _, x, _, e, _, s] => return .forOf false (.decl .var (← forBinding x) none) (← expr e) (← statement s)
  | n%"ForInOfStatement.6", [_, _, d, _, e, _, s] => return .forOf false (← forDeclaration d) (← expr e) (← statement s)
  | n%"ForInOfStatement.7", [_, _, _, t, _, e, _, s] => return .forOf true (.assign (← assigned t)) (← expr e) (← statement s)
  | n%"ForInOfStatement.8", [_, _, _, _, x, _, e, _, s] => return .forOf true (.decl .var (← forBinding x) none) (← expr e) (← statement s)
  | n%"ForInOfStatement.9", [_, _, _, d, _, e, _, s] => return .forOf true (← forDeclaration d) (← expr e) (← statement s)
  | n%"ForInOfStatement.10", [_, _, _, x, v, _, e, _, s] => return .forIn (.decl .var (← binding x) (← initializer v)) (← expr e) (← statement s)
  | n%"ContinueStatement.1", _ | n%"ContinueStatement.2", _ => return .continue_ (← label n)
  | n%"BreakStatement.1", _ | n%"BreakStatement.2", _ => return .break_ (← label n)
  | n%"ReturnStatement.1", _ => return .return_ none
  | n%"ReturnStatement.2", [_, e, _] => return .return_ (some (← expr e))
  | n%"WithStatement.1", [_, _, e, _, s] => return .with_ (← expr e) (← statement s)
  | n%"SwitchStatement.1", [_, _, e, _, b] => return .switch (← expr e) (← cases b)
  | n%"LabelledStatement.1", [l, _, s] => return .labelled (← variableIn src l) (← statement s)
  | n%"ThrowStatement.1", [_, e, _] => return .throw (← expr e)
  | n%"TryStatement.1", [_, b, c] => return .try_ (← blockOf b) (some (← handler c)) none
  | n%"TryStatement.2", [_, b, f] => return .try_ (← blockOf b) none (some (← finalizer f))
  | n%"TryStatement.3", [_, b, c, f] => return .try_ (← blockOf b) (some (← handler c)) (some (← finalizer f))
  | n%"DebuggerStatement.1", _ => return .debugger
  | n%"FunctionDeclaration.1", _ | n%"FunctionDeclaration.2", _ | n%"GeneratorDeclaration.1", _ | n%"GeneratorDeclaration.2", _
  | n%"AsyncFunctionDeclaration.1", _ | n%"AsyncFunctionDeclaration.2", _ | n%"AsyncGeneratorDeclaration.1", _ | n%"AsyncGeneratorDeclaration.2", _ =>
    return .func (← function n)
  | n%"ClassDeclaration.1", [_, x, t] => return .class_ (← classOf x t)
  | n%"ClassDeclaration.2", [_, t] => return .class_ (← classOf .absent t)
  | n%"ImportDeclaration.1", [_, c, f, w, _] => return .importFrom (← imports c) (← source f) (← attributes w)
  | n%"ImportDeclaration.2", [_, m, w, _] => return .importFrom ⟨none, none, none⟩ (← moduleName m) (← attributes w)
  | n%"ExportDeclaration.1", [_, c, f, w, _] =>
    let from_ ← source f
    let attributes ← attributes w
    match c.alt, c.kids with
    | n%"ExportFromClause.1", _ => return .exportAll none from_ attributes
    | n%"ExportFromClause.2", [_, _, x] => return .exportAll (some (← moduleName x)) from_ attributes
    | _, [ns] => return .exportNames (← exports ns) (some from_) attributes
    | _, _ => unknown "an export" n
  | n%"ExportDeclaration.2", [_, ns, _] => return .exportNames (← exports ns) none []
  | n%"ExportDeclaration.3", [_, s] | n%"ExportDeclaration.4", [_, s] => return .exportDecl (← statement s)
  | n%"ExportDeclaration.5", [_, _, s] | n%"ExportDeclaration.6", [_, _, s] => return .exportDefault (← statement s)
  | n%"ExportDeclaration.7", [_, _, e, _] => return .exportDefault (.expr (← expr e))
  | _, [k] => match k with
    | .node .. => statement k
    | _ => unknown "a statement" n
  | _, _ => unknown "a statement" n
where
  forBinding (n : ParseNode) : R Pattern := do
    let [x] := n.kids | unknown "a binding" n
    binding x
  forDeclaration (n : ParseNode) : R ForStart := do
    let [k, x] := n.kids | unknown "a declaration" n
    return .decl (kindOf k) (← forBinding x) none
  cases (n : ParseNode) : R (List Case) := do
    let list : ParseNode → R (List Case) := fun n => match n with
      | .absent => pure []
      | n => (listOf n%"CaseClauses" n).mapM fun c => do
        let [_, e, _, ss] := c.kids | unknown "a case" c
        return ⟨some (← expr e), ← statements ss⟩
    match n.kids with
    | [_, cs, _] => list cs
    | [_, as, d, bs, _] =>
      let [_, _, ss] := d.kids | unknown "a case" d
      return (← list as) ++ [⟨none, ← statements ss⟩] ++ (← list bs)
    | _ => unknown "a switch" n
  handler (n : ParseNode) : R Handler := do
    match n.kids with
    | [_, _, p, _, b] =>
      let [x] := p.kids | unknown "a handler" n
      return ⟨some (← binding x), ← blockOf b⟩
    | [_, b] => return ⟨none, ← blockOf b⟩
    | _ => unknown "a handler" n
  finalizer (n : ParseNode) : R (List Stmt) := do
    let [_, b] := n.kids | unknown "a finalizer" n
    blockOf b
  moduleName (n : ParseNode) : R String := do
    let n := down (fun nt => Nat.beq nt n%"IdentifierName" || Nat.beq nt n%"StringLiteral") n
    if Nat.beq n.nonterminal n%"StringLiteral" then return Source.toText (← stringIn src n) else nameIn src n
  source (n : ParseNode) : R String := do
    let [_, m] := n.kids | unknown "a module" n
    moduleName m
  attributes (n : ParseNode) : R (List (String × String)) := do
    match n.kids with
    | _ :: _ :: es :: _ => entries es
    | _ => return []
  entries (n : ParseNode) : R (List (String × String)) := do
    match n.nonterminal, n.kids with
    | n%"WithEntries", k :: _ :: v :: rest =>
      let here := (← moduleName k, Source.toText (← stringIn src v))
      match rest with
      | [_, es] => return here :: (← entries es)
      | _ => return [here]
    | _, _ => return []
  exports (n : ParseNode) : R (List (String × String)) := do
    match n.kids with
    | _ :: es :: _ :: _ => (listOf n%"ExportsList" es).mapM fun e => do
      match e.kids with
      | [x] => let x ← moduleName x; return (x, x)
      | [x, _, y] => return (← moduleName x, ← moduleName y)
      | _ => unknown "an export" e
    | _ => return []
  imports (n : ParseNode) : R Imports := do
    match n.alt, n.kids with
    | n%"ImportClause.1", [d] => return ⟨some (← nameIn src d), none, none⟩
    | n%"ImportClause.2", [a] => return ⟨none, some (← all a), none⟩
    | n%"ImportClause.3", [s] => return ⟨none, none, some (← some_ s)⟩
    | n%"ImportClause.4", [d, _, a] => return ⟨some (← nameIn src d), some (← all a), none⟩
    | n%"ImportClause.5", [d, _, s] => return ⟨some (← nameIn src d), none, some (← some_ s)⟩
    | _, _ => unknown "an import" n
  all (n : ParseNode) : R String := do
    let [_, _, x] := n.kids | unknown "an import" n
    nameIn src x
  some_ (n : ParseNode) : R (List (String × String)) := do
    match n.kids with
    | _ :: is :: _ :: _ => (listOf n%"ImportsList" is).mapM fun i => do
      match i.kids with
      | [x] => let x ← nameIn src x; return (x, x)
      | [x, _, y] => return (← moduleName x, ← nameIn src y)
      | _ => unknown "an import" i
    | _ => return []

end

end

end Read

/-- The view of a script or of a module. -/
def viewOf (src : Source) (tree : ParseNode) : Except String Script := Read.bodyOf src.toArray tree

end Minify.Syntax
