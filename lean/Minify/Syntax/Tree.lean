import Minify.Source

/-!
# The view: a typed syntax tree

What the search and the printer work on (spec 050 FR2): statements, expressions and patterns instead of chains of productions. It has every construct of ES2026 with
Annex B, for scripts and for modules. What means nothing is not in it: parentheses, the quotes of a String, the digits that a number was written with, a trailing comma.

Nothing here is trusted. What is printed from a view is a script like any other, and the check decides whether it is used (spec 001 DEC-3).
-/

namespace Minify.Syntax

/-- The code units of a text that can have half of a surrogate pair in it. Names have none, and are `String`s. -/
abbrev Units := List Nat

inductive UnaryOp where
  | delete | void | typeof | plus | minus | bitNot | not
deriving DecidableEq, Hashable, Repr, Inhabited

/-- The operators with two operands, those that don't always evaluate the second one included. -/
inductive BinaryOp where
  | exp | mul | div | rem | add | sub | shl | sar | shr | lt | gt | le | ge | instanceOf | isIn | eq | ne | same | notSame
  | bitAnd | bitXor | bitOr | and | or | coalesce
deriving DecidableEq, Hashable, Repr, Inhabited

/-- `var`, `let` and `const`. -/
inductive DeclKind where
  | var | let_ | const
deriving DecidableEq, Hashable, Repr, Inhabited

inductive MethodKind where
  | method | get | set
deriving DecidableEq, Hashable, Repr, Inhabited

mutual

inductive Expr where
  | name (x : String)
  | this
  | null
  | bool (b : Bool)
  /-- A number without its sign. -/
  | num (x : Float)
  | big (n : Nat)
  | str (s : Units)
  /-- A regular expression as it is written, `/…/flags`. -/
  | regex (text : Units)
  /-- A template, by the values of its texts: one more than expressions. -/
  | template (texts : List Units) (es : List Expr)
  /-- A template with a function that gets it, by the texts as they are written. -/
  | tagged (tag : Expr) (raws : List Units) (es : List Expr)
  | array (items : List Item)
  | object (ps : List Property)
  | func (f : Func)
  | class_ (c : Class)
  | unary (op : UnaryOp) (e : Expr)
  /-- `++e`, `e++`, `--e` and `e--`. -/
  | update (prefixed up : Bool) (e : Expr)
  | binary (op : BinaryOp) (a b : Expr)
  /-- `#x in e` -/
  | hasPrivate (x : String) (e : Expr)
  /-- `t = e`, or `t op= e`. -/
  | assign (op : Option BinaryOp) (t : Pattern) (e : Expr)
  | cond (c a b : Expr)
  /-- Expressions with commas. One alone stands for parentheses that mean something: `(f) = function () {}` gives the function no name. -/
  | seq (es : List Expr)
  /-- `e.k`, `e[k]` and `e.#k`; with `?.` when `opt`. -/
  | member (e : Expr) (opt : Bool) (k : Key)
  | call (f : Expr) (opt : Bool) (args : List Item)
  | new (f : Expr) (args : List Item)
  /-- What a `?.` in it skips when it finds nothing. -/
  | chain (e : Expr)
  | yield (e : Option Expr)
  | yieldAll (e : Expr)
  | await (e : Expr)
  | newTarget
  | importMeta
  /-- `super`, which is only the start of a member or of a call. -/
  | super
  /-- `import` as the start of a call. -/
  | import

/-- An element of an array, or an argument. -/
inductive Item where
  | hole
  | expr (e : Expr)
  | spread (e : Expr)

/-- The name of a property. -/
inductive Key where
  | name (x : String)
  | computed (e : Expr)
  | hidden (x : String)

inductive Property where
  | value (k : Key) (e : Expr)
  | method (k : Key) (kind : MethodKind) (f : Func)
  | spread (e : Expr)

/-- What is bound or assigned: a name, a place, or a pattern of these. -/
inductive Pattern where
  | target (e : Expr)
  | object (ps : List PatternProperty) (rest : Option Pattern)
  | array (ps : List Slot) (rest : Option Pattern)

inductive PatternProperty where
  | mk (k : Key) (p : Pattern) (init : Option Expr)

/-- A pattern and its value: a declaration, a parameter with its default, or an element of an array pattern. -/
inductive Slot where
  | hole
  | slot (p : Pattern) (init : Option Expr)

/-- A function of any kind. An arrow function whose body is an expression has one `return`. -/
structure Func where
  name : Option String
  arrow : Bool
  async : Bool
  generator : Bool
  params : List Slot
  rest : Option Pattern
  body : List Stmt
  /-- So many of the last parameters are variables: no call gives them a value. The search makes these, and reading a script doesn't. -/
  locals : Nat := 0

structure Class where
  name : Option String
  extends_ : Option Expr
  elements : List ClassElement

inductive ClassElement where
  | method (static : Bool) (k : Key) (kind : MethodKind) (f : Func)
  | field (static : Bool) (k : Key) (init : Option Expr)
  | block (body : List Stmt)

inductive Stmt where
  | expr (e : Expr)
  /-- A String at the start of a body, as it is written: `"use strict"`. -/
  | directive (text : Units)
  | decl (kind : DeclKind) (ds : List Slot)
  | func (f : Func)
  | class_ (c : Class)
  | block (ss : List Stmt)
  | empty
  | if_ (c : Expr) (a : Stmt) (b : Option Stmt)
  /-- `start` is a declaration or an expression. -/
  | for_ (start : Option Stmt) (test step : Option Expr) (body : Stmt)
  /-- `start` is a declaration without a value, or with one in Annex B. -/
  | forIn (start : ForStart) (e : Expr) (body : Stmt)
  | forOf (await : Bool) (start : ForStart) (e : Expr) (body : Stmt)
  | while_ (c : Expr) (body : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  | return_ (e : Option Expr)
  | break_ (label : Option String)
  | continue_ (label : Option String)
  | throw (e : Expr)
  | try_ (body : List Stmt) (handler : Option Handler) (finalizer : Option (List Stmt))
  | switch (e : Expr) (cases : List Case)
  | labelled (label : String) (s : Stmt)
  | with_ (e : Expr) (s : Stmt)
  | debugger
  | importFrom (names : Imports) (source : String) (attributes : List (String × String))
  /-- `export * from` and `export * as x from`. -/
  | exportAll (as_ : Option String) (source : String) (attributes : List (String × String))
  /-- `export {x as y}`, from another module when `source` is there. -/
  | exportNames (names : List (String × String)) (source : Option String) (attributes : List (String × String))
  | exportDecl (s : Stmt)
  /-- A function or a class here is a declaration, maybe without a name. -/
  | exportDefault (s : Stmt)

inductive ForStart where
  | decl (kind : DeclKind) (p : Pattern) (init : Option Expr)
  | assign (p : Pattern)

structure Handler where
  param : Option Pattern
  body : List Stmt

structure Case where
  test : Option Expr
  body : List Stmt

/-- What an `import` declaration binds: the default export, the whole module, and some exports, each with its name here. -/
structure Imports where
  default_ : Option String
  all : Option String
  some_ : Option (List (String × String))

end

deriving instance BEq for Expr, Item, Key, Property, Pattern, PatternProperty, Slot, Func, Class, ClassElement, Stmt, ForStart, Handler, Case, Imports
deriving instance Inhabited for Expr, Item, Key, Property, Pattern, PatternProperty, Slot, Func, Class, ClassElement, Stmt, ForStart, Handler, Case, Imports

/-- A script or a module: its statements. -/
abbrev Script := List Stmt

namespace Expr

/-- A String of the language. -/
def text (s : String) : Expr := .str (Source.ofString s)

def undefined : Expr := .unary .void (.num 0)

end Expr

/-! ## Going through a tree -/

/-- What is done with the parts of a tree. `target` gets what is assigned or bound, which is no expression that is evaluated. -/
structure Visit (m : Type → Type) where
  expr : Expr → m Expr
  stmt : Stmt → m Stmt
  /-- The statements of a script, of a function or of a block. -/
  stmts : List Stmt → m (List Stmt)
  target : Expr → m Expr

/-- Nothing is done. -/
instance {m : Type → Type} [Applicative m] : Inhabited (Visit m) := ⟨⟨pure, pure, pure, pure⟩⟩

section
variable {m : Type → Type} [Applicative m]

/-- Each element of a list, from left to right. -/
def each {α β : Type} (f : α → m β) : List α → m (List β)
  | [] => pure []
  | a :: as => List.cons <$> f a <*> each f as

/-- What is there, if it is. -/
def maybe {α β : Type} (f : α → m β) : Option α → m (Option β)
  | none => pure none
  | some a => some <$> f a

namespace Visit
variable (v : Visit m)

def item : Item → m Item
  | .hole => pure .hole
  | .expr e => .expr <$> v.expr e
  | .spread e => .spread <$> v.expr e

def key : Key → m Key
  | .computed e => .computed <$> v.expr e
  | k => pure k

mutual
/-- The expressions in a pattern, and the places that it assigns to. -/
def pattern : Pattern → m Pattern
  | .target e => .target <$> v.target e
  | .object ps rest => .object <$> patternProperties ps <*> patternMaybe rest
  | .array ps rest => .array <$> slots ps <*> patternMaybe rest
def patternMaybe : Option Pattern → m (Option Pattern)
  | none => pure none
  | some p => some <$> pattern p
def patternProperties : List PatternProperty → m (List PatternProperty)
  | [] => pure []
  | .mk k p init :: ps => List.cons <$> (.mk <$> v.key k <*> pattern p <*> maybe v.expr init) <*> patternProperties ps
def slots : List Slot → m (List Slot)
  | [] => pure []
  | .hole :: ps => List.cons .hole <$> slots ps
  | .slot p init :: ps => List.cons <$> (.slot <$> pattern p <*> maybe v.expr init) <*> slots ps
end

def func (f : Func) : m Func :=
  (fun params rest body => { f with params, rest, body }) <$> v.slots f.params <*> v.patternMaybe f.rest <*> v.stmts f.body

def property : Property → m Property
  | .value k e => .value <$> v.key k <*> v.expr e
  | .method k kind f => (.method · kind ·) <$> v.key k <*> v.func f
  | .spread e => .spread <$> v.expr e

def element : ClassElement → m ClassElement
  | .method s k kind f => (.method s · kind ·) <$> v.key k <*> v.func f
  | .field s k init => .field s <$> v.key k <*> maybe v.expr init
  | .block body => .block <$> v.stmts body

def class_ (c : Class) : m Class :=
  (fun extends_ elements => { c with extends_, elements }) <$> maybe v.expr c.extends_ <*> each v.element c.elements

def forStart : ForStart → m ForStart
  | .decl kind p init => .decl kind <$> v.pattern p <*> maybe v.expr init
  | .assign p => .assign <$> v.pattern p

/-- The parts of an expression, one level deep. -/
def inExpr : Expr → m Expr
  | .template ts es => .template ts <$> each v.expr es
  | .tagged f ts es => (.tagged · ts ·) <$> v.expr f <*> each v.expr es
  | .array is => .array <$> each v.item is
  | .object ps => .object <$> each v.property ps
  | .func f => .func <$> v.func f
  | .class_ c => .class_ <$> v.class_ c
  | .unary op e => .unary op <$> v.expr e
  | .update p up e => .update p up <$> v.target e
  | .binary op a b => .binary op <$> v.expr a <*> v.expr b
  | .hasPrivate x e => .hasPrivate x <$> v.expr e
  | .assign op t e => .assign op <$> v.pattern t <*> v.expr e
  | .cond c a b => .cond <$> v.expr c <*> v.expr a <*> v.expr b
  | .seq es => .seq <$> each v.expr es
  | .member e opt k => (.member · opt ·) <$> v.expr e <*> v.key k
  | .call f opt args => (.call · opt ·) <$> v.expr f <*> each v.item args
  | .new f args => .new <$> v.expr f <*> each v.item args
  | .chain e => .chain <$> v.expr e
  | .yield e => .yield <$> maybe v.expr e
  | .yieldAll e => .yieldAll <$> v.expr e
  | .await e => .await <$> v.expr e
  | e => pure e

/-- The parts of a statement, one level deep. -/
def inStmt : Stmt → m Stmt
  | .expr e => .expr <$> v.expr e
  | .decl kind ds => .decl kind <$> v.slots ds
  | .func f => .func <$> v.func f
  | .class_ c => .class_ <$> v.class_ c
  | .block ss => .block <$> v.stmts ss
  | .if_ c a b => .if_ <$> v.expr c <*> v.stmt a <*> maybe v.stmt b
  | .for_ start test step body => .for_ <$> maybe v.stmt start <*> maybe v.expr test <*> maybe v.expr step <*> v.stmt body
  | .forIn start e body => .forIn <$> v.forStart start <*> v.expr e <*> v.stmt body
  | .forOf a start e body => .forOf a <$> v.forStart start <*> v.expr e <*> v.stmt body
  | .while_ c body => .while_ <$> v.expr c <*> v.stmt body
  | .doWhile body c => .doWhile <$> v.stmt body <*> v.expr c
  | .return_ e => .return_ <$> maybe v.expr e
  | .throw e => .throw <$> v.expr e
  | .try_ body handler finalizer =>
    .try_ <$> v.stmts body <*> maybe (fun h => (fun param body => ⟨param, body⟩) <$> v.patternMaybe h.param <*> v.stmts h.body) handler <*> maybe v.stmts finalizer
  | .switch e cases => .switch <$> v.expr e <*> each (fun c => (fun test body => ⟨test, body⟩) <$> maybe v.expr c.test <*> v.stmts c.body) cases
  | .labelled l s => .labelled l <$> v.stmt s
  | .with_ e s => .with_ <$> v.expr e <*> v.stmt s
  | .exportDecl s => .exportDecl <$> v.stmt s
  | .exportDefault s => .exportDefault <$> v.stmt s
  | s => pure s

/-- What is evaluated in a place that is assigned. A name has nothing. -/
def inTarget : Expr → m Expr
  | .name x => pure (.name x)
  | e => v.inExpr e

end Visit

end

end Minify.Syntax
