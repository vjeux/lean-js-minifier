import Minify.Syntax.Literals

/-!
# Printing a view

The shortest text of a view: no white space but where two tokens would run together (spec 050 FR3), no parentheses but those that the grammar needs (FR4), each literal in its
shortest form (FR5), and a semicolon only where the grammar doesn't put it itself. The printer changes nothing of the tree. What it prints is parsed again by whoever uses it, so a
mistake here costs an output and is never a wrong one (spec 050 DEC-1).
-/

namespace Minify.Syntax

namespace Print

/-- What has been printed. -/
structure Out where
  units : Array Nat := #[]
  /-- Where the last token begins. -/
  last : Nat := 0
  /-- Whether the last token is a regular expression, whose flags would go on with a word. -/
  isRegex : Bool := false
  /-- Whether a semicolon has to come before the next token, but before a `}`. -/
  due : Bool := false
  /-- Where a statement, the body of an arrow function, the head of a `for`, that of a `for`-`of` and an `export default` begin: some tokens can't be the first there. -/
  statementAt : Option Nat := none
  arrowAt : Option Nat := none
  forAt : Option Nat := none
  ofAt : Option Nat := none
  exportAt : Option Nat := none
  /-- Where a `do` statement ends. It needs no semicolon, but would take the one of an empty statement behind it. -/
  doEnds : Option Nat := none

abbrev P := StateM Out

/-- A code unit that can be part of a name or of a number, or that begins an escape of one. -/
def isWord (c : Nat) : Bool :=
  (0x30 ≤ c && c ≤ 0x39) || (0x41 ≤ c && c ≤ 0x5A) || (0x61 ≤ c && c ≤ 0x7A) || c == 0x24 || c == 0x5F || c == 0x5C || 0x80 ≤ c

/-- Whether the last token, which begins at `last`, and the next one would be read as others without a space. -/
def needsSpace (us : Array Nat) (last : Nat) (isRegex : Bool) (t : Units) : Bool :=
  match us.back?, t with
  | some x, y :: rest =>
    let isAlone := last + 1 == us.size
    (isWord x && isWord y) || (isRegex && isWord y) ||
    -- `a+ +b` and `a- --b`, but not `a++ +b`
    (isAlone && ((x == 0x2B && y == 0x2B) || (x == 0x2D && y == 0x2D))) ||
    -- `a/ /b/`, and `a< /script>/` as a page would end there
    (isAlone && y == 0x2F && (x == 0x2F || x == 0x3C)) ||
    -- `1 .x`
    (y == 0x2E && last < us.size && isPlainInteger us last) ||
    -- `a<! --b`, as `<!--` is a comment (§B.1.1)
    (x == 0x21 && y == 0x2D && rest == [0x2D] && us.size ≥ 2 && us[us.size - 2]! == 0x3C)
  | _, _ => false
where
  isPlainInteger (us : Array Nat) (start : Nat) : Bool := (us.extract start us.size).all fun c => 0x30 ≤ c && c ≤ 0x39

/-- The text with one token more. (The units are taken out of `o`, so that they aren't copied.) -/
def Out.add (o : Out) (t : Units) (isRegex isGlued : Bool := false) : Out :=
  match o with
  | ⟨us, last, wasRegex, due, statementAt, arrowAt, forAt, ofAt, exportAt, doEnds⟩ =>
    let us := if due then us.push 0x3B else us
    let last := if due then us.size - 1 else last
    let us := if !isGlued && needsSpace us last (wasRegex && !due) t then us.push 0x20 else us
    let start := us.size
    ⟨t.foldl Array.push us, start, isRegex, false, statementAt, arrowAt, forAt, ofAt, exportAt, doEnds⟩

/-- The semicolon that is due. -/
def flush : P Unit := modify fun o => if o.due then { o with due := false }.add [0x3B] else o

def units (t : Units) : P Unit := modify (·.add t)

def token (s : String) : P Unit := units (Source.ofString s)

/-- The end of a block: a semicolon before it isn't needed. -/
def closeBrace : P Unit := do
  modify fun o => { o with due := false }
  token "}"

def semicolon : P Unit := modify fun o => { o with due := true }

/-- Whether what is printed next comes first at one of these places. -/
def isAt (places : Out → List (Option Nat)) : P Bool := return (places (← get)).any (· == some (← get).units.size)

def inParens (wrap : Bool) (p : P Unit) : P Unit := do
  if wrap then token "("; p; token ")" else p

/-! ## Levels

How tightly the parts of an expression are bound. An expression that stands where a tighter one is needed gets parentheses. -/

def ofComma := 0
def ofAssign := 1
def ofCond := 2
def ofCoalesce := 3
def ofBitOr := 6
def ofExp := 14
def ofUnary := 15
def ofUpdate := 16
/-- `new f`, and a chain with `?.`. -/
def ofLeft := 17
def ofCall := 18
def ofMember := 19

def levelOf : BinaryOp → Nat
  | .coalesce => ofCoalesce
  | .or => 4
  | .and => 5
  | .bitOr => ofBitOr
  | .bitXor => 7
  | .bitAnd => 8
  | .eq | .ne | .same | .notSame => 9
  | .lt | .gt | .le | .ge | .instanceOf | .isIn => 10
  | .shl | .sar | .shr => 11
  | .add | .sub => 12
  | .mul | .div | .rem => 13
  | .exp => ofExp

def binaryText : BinaryOp → String
  | .exp => "**" | .mul => "*" | .div => "/" | .rem => "%" | .add => "+" | .sub => "-" | .shl => "<<" | .sar => ">>" | .shr => ">>>"
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .instanceOf => "instanceof" | .isIn => "in"
  | .eq => "==" | .ne => "!=" | .same => "===" | .notSame => "!=="
  | .bitAnd => "&" | .bitXor => "^" | .bitOr => "|" | .and => "&&" | .or => "||" | .coalesce => "??"

def unaryText : UnaryOp → String
  | .delete => "delete" | .void => "void" | .typeof => "typeof" | .plus => "+" | .minus => "-" | .bitNot => "~" | .not => "!"

def kindText : DeclKind → String
  | .var => "var" | .let_ => "let" | .const => "const"

/-- Whether what `new` calls has a call in it, which would be read as the arguments of `new`. -/
def hasCall : Expr → Bool
  | .call .. | .chain _ => true
  | .member e .. => hasCall e
  | .tagged f .. => hasCall f
  | _ => false

/-- Whether an `else` behind a statement would belong to an `if` at its end. -/
def endsWithIf : Stmt → Bool
  | .if_ _ _ none => true
  | .if_ _ _ (some b) => endsWithIf b
  | .for_ _ _ _ s | .forIn _ _ s | .forOf _ _ _ s | .while_ _ s | .labelled _ s | .with_ _ s => endsWithIf s
  | _ => false

/-- Whether a statement can't be the body of another one without a block. -/
def needsBlock : Stmt → Bool
  | .decl .let_ _ | .decl .const _ | .class_ _ => true
  | _ => false

def isPlainParam : List Slot → Option Pattern → Option String
  | [.slot (.target (.name x)) none], none => some x
  | _, _ => none

/-- Things with commas between them. -/
def list {α : Type} (p : α → P Unit) : List α → P Unit
  | [] => pure ()
  | [a] => p a
  | a :: as => do p a; token ","; list p as

mutual

/-- An expression where one of at least this level is needed. In the head of a `for` an `in` needs parentheses. -/
partial def expr (e : Expr) (level : Nat) (noIn : Bool := false) : P Unit := do
  match e with
  | .name x => inParens ((x == "let" || x == "async") && (← isAt fun o => [o.ofAt])) (token x)
  | .this => token "this"
  | .null => token "null"
  | .bool b => token (if b then "true" else "false")
  | .num x => units (numberText x)
  | .big n => units (decimalText n ++ [0x6E])
  | .str s => units (stringText s true)
  | .regex t => modify (·.add t (isRegex := true))
  | .template ts es => template (ts.map fun t => ((quotedBy 0x60 t).drop 1).dropLast) es
  | .tagged f ts es => do expr f ofCall noIn; template ts es
  | .array is =>
    token "["
    list item is
    if is.getLast? matches some .hole then token ","
    token "]"
  | .object ps =>
    inParens (← isAt fun o => [o.statementAt, o.arrowAt]) do
      token "{"; list property ps; token "}"
  | .func f =>
    if f.arrow then inParens (level > ofAssign) (arrow f (noIn && level ≤ ofAssign))
    else inParens (← isAt fun o => [o.statementAt, o.exportAt]) (function f)
  | .class_ c => inParens (← isAt fun o => [o.statementAt, o.exportAt]) (class_ c)
  | .unary op e => inParens (level > ofUnary) do token (unaryText op); expr e ofUnary
  | .update prefixed up e =>
    let op := if up then "++" else "--"
    inParens (level > ofUpdate) do
      if prefixed then token op; expr e ofUnary else expr e ofLeft; token op
  | .binary op a b =>
    let here := levelOf op
    let wrap := level > here || (noIn && op == .isIn)
    let noIn := noIn && !wrap
    let (l, r) := match op with
      | .exp => (ofUpdate, ofExp)
      | .coalesce => (if a matches .binary .coalesce _ _ then ofCoalesce else ofBitOr, ofBitOr)
      | _ => (here, here + 1)
    inParens wrap do expr a l noIn; token (binaryText op); expr b r noIn
  | .hasPrivate x e =>
    let wrap := level > levelOf .isIn || noIn
    inParens wrap do token ("#" ++ x); token "in"; expr e (levelOf .isIn + 1)
  | .assign op t e =>
    let isPattern ← match t with
      | .object .. => isAt fun o => [o.statementAt, o.arrowAt]
      | _ => pure false
    let wrap := level > ofAssign || isPattern
    inParens wrap do
      pattern t
      token (match op with | none => "=" | some op => binaryText op ++ "=")
      expr e ofAssign (noIn && !wrap)
  | .cond c a b =>
    let wrap := level > ofCond
    inParens wrap do
      expr c ofCoalesce (noIn && !wrap); token "?"; expr a ofAssign; token ":"; expr b ofAssign (noIn && !wrap)
  | .seq [e] => do token "("; expr e ofComma; token ")"
  | .seq es =>
    let wrap := level > ofComma
    inParens wrap (list (expr · ofAssign (noIn && !wrap)) es)
  | .member (.name "let") opt (.computed k) =>
    inParens (← isAt fun o => [o.statementAt, o.forAt, o.ofAt]) (token "let")
    member opt (.computed k)
  | .member e opt k => expr e ofCall; member opt k
  | .call f opt as => do
    expr f ofCall
    if opt then token "?."
    arguments as
  | .new f as =>
    let bare := as.isEmpty && level ≤ ofLeft
    inParens (level > ofMember) do
      token "new"
      if hasCall f then inParens true (expr f ofComma) else expr f (if bare then ofLeft else ofMember)
      unless bare do arguments as
  | .chain e => inParens (level > ofLeft) (expr e ofCall)
  | .yield none => inParens (level > ofAssign) (token "yield")
  | .yield (some e) => inParens (level > ofAssign) do token "yield"; expr e ofAssign (noIn && level ≤ ofAssign)
  | .yieldAll e => inParens (level > ofAssign) do token "yield"; token "*"; expr e ofAssign (noIn && level ≤ ofAssign)
  | .await e => inParens (level > ofUnary) do token "await"; expr e ofUnary
  | .newTarget => do token "new"; token "."; token "target"
  | .importMeta => do token "import"; token "."; token "meta"
  | .super => token "super"
  | .import => token "import"

partial def member (opt : Bool) : Key → P Unit
  | .name x => do
    if isIdentifier x then token (if opt then "?." else "."); token x
    else do
      if opt then token "?."
      token "["; units (keyText x); token "]"
  | .computed e => do
    if opt then token "?."
    token "["; expr e ofComma; token "]"
  | .hidden x => do token (if opt then "?." else "."); token ("#" ++ x)

partial def arguments (as : List Item) : P Unit := do token "("; list item as; token ")"

partial def item : Item → P Unit
  | .hole => pure ()
  | .expr e => expr e ofAssign
  | .spread e => do token "..."; expr e ofAssign

/-- A template, by the texts as they are written. -/
partial def template (ts : List Units) (es : List Expr) : P Unit := do
  match ts, es with
  | t :: ts, [] => do units (0x60 :: t ++ [0x60]); rest ts []
  | t :: ts, e :: es => do units (0x60 :: t ++ [0x24, 0x7B]); expr e ofComma; rest ts es
  | [], _ => pure ()
where
  rest : List Units → List Expr → P Unit
    | [], _ => pure ()
    | t :: _, [] => glued (0x7D :: t ++ [0x60])
    | t :: ts, e :: es => do glued (0x7D :: t ++ [0x24, 0x7B]); expr e ofComma; rest ts es
  glued (t : Units) : P Unit := modify (·.add t (isGlued := true))

/-- The name of a property in an object, a class or a pattern. -/
partial def key : Key → P Unit
  | .name x => units (keyText x)
  | .computed e => do token "["; expr e ofAssign; token "]"
  | .hidden x => token ("#" ++ x)

partial def property : Property → P Unit
  | .value k e => do
    let isShort := match k, e with
      | .name x, .name y => x == y && x != "__proto__"
      | .computed (.str s), .name y => y == "__proto__" && s == Source.ofString y
      | _, _ => false
    if isShort then expr e ofAssign else key k; token ":"; expr e ofAssign
  | .method k kind f => method k kind f
  | .spread e => do token "..."; expr e ofAssign

partial def method (k : Key) (kind : MethodKind) (f : Func) : P Unit := do
  match kind with
  | .get => token "get"
  | .set => token "set"
  | .method =>
    if f.async then token "async"
    if f.generator then token "*"
  key k
  params f.params f.rest
  block f.body true

partial def params (ps : List Slot) (rest : Option Pattern) : P Unit := do
  token "("
  list slot ps
  if let some r := rest then
    unless ps.isEmpty do token ","
    token "..."; pattern r
  token ")"

partial def function (f : Func) : P Unit := do
  if f.async then token "async"
  token "function"
  if f.generator then token "*"
  if let some x := f.name then token x
  params f.params f.rest
  block f.body true

partial def arrow (f : Func) (noIn : Bool) : P Unit := do
  if f.async then token "async"
  match isPlainParam f.params f.rest with
  | some x => token x
  | none => params f.params f.rest
  token "=>"
  match f.body with
  | [.return_ (some e)] =>
    modify fun o => { o with arrowAt := some o.units.size }
    expr e ofAssign noIn
  | body => block body true

partial def class_ (c : Class) : P Unit := do
  token "class"
  if let some x := c.name then token x
  if let some e := c.extends_ then token "extends"; expr e ofLeft
  token "{"
  for m in c.elements do
    match m with
    | .method s k kind f => do
      if s then token "static"
      method k kind f
    | .field s k init => do
      if s then token "static"
      key k
      if let some e := init then token "="; expr e ofAssign
      semicolon
    | .block ss => do token "static"; block ss false
  closeBrace

partial def pattern : Pattern → P Unit
  | .target e => expr e ofLeft
  | .object ps rest => do
    token "{"
    list patternProperty ps
    if let some r := rest then
      unless ps.isEmpty do token ","
      token "..."; pattern r
    token "}"
  | .array ps rest => do
    token "["
    list slot ps
    if let some r := rest then
      unless ps.isEmpty do token ","
      token "..."; pattern r
    else if ps.getLast? matches some .hole then token ","
    token "]"

partial def patternProperty : PatternProperty → P Unit
  | .mk k p init => do
    let isShort := match k, p with
      | .name x, .target (.name y) => x == y
      | _, _ => false
    unless isShort do key k; token ":"
    slot (.slot p init)

partial def slot : Slot → P Unit
  | .hole => pure ()
  | .slot p init => do
    pattern p
    if let some e := init then token "="; expr e ofAssign

/-- The declarations in the head of a `for`, where an `in` needs parentheses. -/
partial def slotNoIn : Slot → P Unit
  | .hole => pure ()
  | .slot p init => do
    pattern p
    if let some e := init then token "="; expr e ofAssign true

/-- Statements between braces. -/
partial def block (ss : List Stmt) (isBody : Bool) : P Unit := do
  token "{"
  if isBody then body ss else ss.forM stmt
  closeBrace

/-- The statements of a script or a function. Where a directive could stand, a String that is none is printed as a template. -/
partial def body (ss : List Stmt) : P Unit := do
  let directives := ss.takeWhile (· matches .directive _)
  directives.forM stmt
  match ss.drop directives.length with
  | .expr (.str s) :: rest => do units (quotedBy 0x60 s); semicolon; rest.forM stmt
  | rest => rest.forM stmt

/-- A statement that belongs to another one. -/
partial def inner (s : Stmt) : P Unit := if needsBlock s then block [s] false else stmt s

partial def stmt (s : Stmt) : P Unit := do
  match s with
  | .expr e =>
    flush
    modify fun o => { o with statementAt := some o.units.size }
    expr e ofComma
    semicolon
  | .directive t => units t; semicolon
  | .decl kind ds => token (kindText kind); list slot ds; semicolon
  | .func f => function f
  | .class_ c => class_ c
  | .block ss => block ss false
  | .empty =>
    if ← isAt fun o => [o.doEnds] then token ";"
    token ";"
  | .if_ c a b =>
    token "if"; token "("; expr c ofComma; token ")"
    match b with
    | none => inner a
    | some b =>
      if endsWithIf a then block [a] false else inner a
      token "else"
      inner b
  | .for_ start test step body =>
    token "for"; token "("
    match start with
    | some (.decl kind ds) => token (kindText kind); list slotNoIn ds
    | some (.expr e) =>
      modify fun o => { o with forAt := some o.units.size }
      expr e ofComma true
    | _ => pure ()
    token ";"
    if let some e := test then expr e ofComma
    token ";"
    if let some e := step then expr e ofComma
    token ")"
    inner body
  | .forIn start e body =>
    token "for"; token "("
    forStart start
    token "in"; expr e ofComma; token ")"
    inner body
  | .forOf isAwait start e body =>
    token "for"
    if isAwait then token "await"
    token "("
    modify fun o => { o with ofAt := some o.units.size }
    forStart start
    token "of"; expr e ofAssign; token ")"
    inner body
  | .while_ c body => token "while"; token "("; expr c ofComma; token ")"; inner body
  | .doWhile body c =>
    token "do"; inner body; token "while"; token "("; expr c ofComma; token ")"
    modify fun o => { o with doEnds := some o.units.size }
  | .return_ e => token "return"; maybeExpr e; semicolon
  | .break_ l => token "break"; l.forM token; semicolon
  | .continue_ l => token "continue"; l.forM token; semicolon
  | .throw e => token "throw"; expr e ofComma; semicolon
  | .try_ ss handler finalizer =>
    token "try"; block ss false
    if let some h := handler then
      token "catch"
      if let some p := h.param then token "("; pattern p; token ")"
      block h.body false
    if let some ss := finalizer then token "finally"; block ss false
  | .switch e cases =>
    token "switch"; token "("; expr e ofComma; token ")"; token "{"
    for c in cases do
      match c.test with
      | some e => token "case"; expr e ofComma
      | none => token "default"
      token ":"
      c.body.forM stmt
    closeBrace
  | .labelled l s => token l; token ":"; inner s
  | .with_ e s => token "with"; token "("; expr e ofComma; token ")"; inner s
  | .debugger => token "debugger"; semicolon
  | .importFrom names source attributes =>
    token "import"
    let mut some_ := false
    if let some x := names.default_ then token x; some_ := true
    if let some x := names.all then
      if some_ then token ","
      token "*"; token "as"; token x; some_ := true
    if let some xs := names.some_ then
      if some_ then token ","
      token "{"; list renamed xs; token "}"; some_ := true
    if some_ then token "from"
    moduleText source
    attributesOf attributes
    semicolon
  | .exportAll as_ source attributes =>
    token "export"; token "*"
    if let some x := as_ then token "as"; moduleName x
    token "from"; moduleText source
    attributesOf attributes
    semicolon
  | .exportNames names source attributes =>
    token "export"; token "{"; list renamed names; token "}"
    if let some m := source then token "from"; moduleText m
    attributesOf attributes
    semicolon
  | .exportDecl s => token "export"; stmt s
  | .exportDefault s =>
    token "export"; token "default"
    match s with
    | .expr e =>
      modify fun o => { o with exportAt := some o.units.size }
      expr e ofAssign
      semicolon
    | s => stmt s
where
  maybeExpr : Option Expr → P Unit
    | none => pure ()
    | some e => expr e ofComma
  forStart : ForStart → P Unit
    | .decl kind p init => do
      token (kindText kind); pattern p
      if let some e := init then token "="; expr e ofAssign true
    | .assign p => do
      modify fun o => { o with forAt := some o.units.size }
      pattern p
  moduleText (s : String) : P Unit := units (stringText (Source.ofString s) false)
  /-- The name of an export, which can be any String. -/
  moduleName (x : String) : P Unit := if isIdentifier x then token x else moduleText x
  renamed (n : String × String) : P Unit := do
    moduleName n.1
    unless n.1 == n.2 do token "as"; moduleName n.2
  attributesOf (as : List (String × String)) : P Unit := do
    unless as.isEmpty do
      token "with"; token "{"
      list (fun (k, v) => do moduleName k; token ":"; moduleText v) as
      token "}"

end

end Print

/-- The text of a script or a module. -/
def print (s : Script) : Source := ((Print.body s).run {}).2.units.toList

end Minify.Syntax
