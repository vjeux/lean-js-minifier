import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Utf16
import Minify.Syntax.PrintTokens

/-!
# Other names

Proposes a script with short names for its variables, its private names and its properties. Nothing here is trusted: it goes by the
spelling of names alone, and whether the result behaves the same is for the check to say (spec 001 DEC-3).

Each name gets one new name everywhere. A property keeps its name when the standard has a property of that name, or when the name stands in a
String or a template of the script.
-/

namespace Minify.Search

open Ecma Minify.Syntax

/-- What a token names. -/
inductive Role where
  | variable
  /-- A variable where it is bound. -/
  | binding
  | property
  | privateName
  /-- `{ a }`, which names a property and a variable. -/
  | both
  | other
deriving BEq, Repr, Inhabited

/-- The alternatives in which one identifier names a property and a variable. -/
def isShorthand (alt : Name) : Bool :=
  [n%"PropertyDefinition.1", n%"CoverInitializedName.1", n%"BindingProperty.1"].any (Nat.beq alt)

/-- The nonterminals with an |IdentifierName| that names a property. -/
def namesProperty (nt : Name) : Bool :=
  [n%"LiteralPropertyName", n%"MemberExpression", n%"CallExpression", n%"CallMemberExpression", n%"OptionalChain", n%"SuperProperty"].any (Nat.beq nt)

mutual
/-- What each token names, in the order of `Syntax.tokens`. `parent` is the nonterminal around, `short` whether the token stands for a property, too,
and `bound` whether a variable is bound here. -/
def rolesOnto (parent : Name) (short bound : Bool) (acc : Array Role) : ParseNode → Array Role
  | .absent => acc
  | .term .. => acc.push .other
  | .node _ alt _ _ _ _ ks _ =>
    let nt := ParseNode.lhs 8 alt
    match isTokenNonterminal nt with
    | true =>
      acc.push <|
        if Nat.beq nt n%"PrivateIdentifier" then .privateName
        else if !Nat.beq nt n%"IdentifierName" then .other
        else if Nat.beq parent n%"Identifier" then (if short then .both else if bound then .binding else .variable)
        else if namesProperty parent then .property else .other
    | false => rolesOntoList nt (short || isShorthand alt) (bound || Nat.beq nt n%"BindingIdentifier") acc ks
/-- `rolesOnto` for the children of a node: only the first one can stand for a property, too. -/
def rolesOntoList (parent : Name) (short bound : Bool) (acc : Array Role) : List ParseNode → Array Role
  | [] => acc
  | k :: ks => rolesOntoList parent false false (rolesOnto parent short bound acc k) ks
end

/-- What each token of a tree names. -/
def roles (t : ParseNode) : Array Role := rolesOnto 0 false false #[] t

mutual
/-- The texts of the variables that a tree binds, in front of `acc`. -/
def boundOnto (src : Array Nat) (acc : List (Array Nat)) : ParseNode → List (Array Nat)
  | .node _ alt _ _ x y ks _ =>
    match Nat.beq (ParseNode.lhs 8 alt) n%"BindingIdentifier" with
    | true => src.extract x y :: acc
    | false => boundOntoList src acc ks
  | _ => acc
/-- `boundOnto` for a list of trees. -/
def boundOntoList (src : Array Nat) (acc : List (Array Nat)) : List ParseNode → List (Array Nat)
  | [] => acc
  | k :: ks => boundOntoList src (boundOnto src acc k) ks
end

abbrev Names := Std.HashMap (Array Nat) (Array Nat)
abbrev NameSet := Std.HashSet (Array Nat)

/-- The words in a text. -/
def wordsOf (t : Array Nat) (acc : NameSet) : NameSet := Id.run do
  let mut out := acc
  let mut word : Array Nat := #[]
  for u in t do
    if isWordUnit u then word := word.push u
    else
      unless word.isEmpty do out := out.insert word
      word := #[]
  unless word.isEmpty do out := out.insert word
  return out

/-- The String keys of a table of properties. -/
partial def keyOf : Notation.PropertyDef → Option (Array Nat)
  | .data (.string s) .. | .accessor (.string s) .. => some s.units.toArray
  | .only _ _ p => keyOf p
  | _ => none

def unitsOf (s : String) : Array Nat := (Source.ofString s).toArray

/-- The names of the standard's own properties, and those that its steps read or make without a table for them. -/
def standardNames : NameSet := Id.run do
  let mut out : NameSet := {}
  for (_, i) in Gen.Es2026.AnnexB.program.intrinsics.toList do
    for p in i.properties do
      if let some k := keyOf p then out := out.insert k
  for p in Gen.Es2026.AnnexB.program.globals do
    if let some k := keyOf p then out := out.insert k
  for s in ["length", "name", "prototype", "constructor", "value", "done", "get", "set", "enumerable", "configurable", "writable", "next", "return", "throw",
      "then", "raw", "index", "input", "groups", "indices", "message", "cause", "errors", "error", "suppressed", "stack", "callee", "caller", "arguments",
      "toJSON", "proxy", "revoke", "promise", "resolve", "reject", "status", "reason", "print", "default", "__proto__"] do
    out := out.insert (unitsOf s)
  return out

/-- The words that no variable can be called. -/
def reserved : NameSet := .ofList <| (["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum",
  "export", "extends", "false", "finally", "for", "function", "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true",
  "try", "typeof", "var", "void", "while", "with", "yield", "let", "static", "implements", "interface", "package", "private", "protected", "public", "arguments",
  "eval", "async", "of", "get", "set"].map unitsOf)

def firstUnits : Array Nat := unitsOf "etnrisoaclduhmpfgbyvwkxjqzTSARECOINMLDPBFHUVGWKYXJQZ_$"
def laterUnits : Array Nat := firstUnits ++ unitsOf "0123456789"

/-- The name with a number: all of one unit first, then of two, and so on. -/
partial def nameAt (n : Nat) : Array Nat :=
  if n < firstUnits.size then #[firstUnits[n]!]
  else
    let m := n - firstUnits.size
    more (m / firstUnits.size) #[firstUnits[m % firstUnits.size]!]
where
  more (n : Nat) (acc : Array Nat) : Array Nat :=
    let acc := acc.push laterUnits[n % laterUnits.size]!
    if n < laterUnits.size then acc else more (n / laterUnits.size - 1) acc

/-- New names for `old`, the first ones the shortest, none of which is in `taken`. A name that would not get shorter keeps itself. -/
def assign (old : List (Array Nat)) (taken : NameSet) : Names := Id.run do
  let mut out : Names := {}
  let mut taken := taken
  let mut n := 0
  for name in old do
    let mut new := nameAt n
    while taken.contains new do
      n := n + 1
      new := nameAt n
    if new.size < name.size then
      out := out.insert name new
      n := n + 1
    else
      out := out.insert name name
    taken := taken.insert (out.getD name name)
  return out

/-- The names in a table of counts, the most frequent first. -/
def byCount (counts : Std.HashMap (Array Nat) Nat) : List (Array Nat) :=
  (counts.toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1.toList ≤ b.1.toList)).map (·.1)

/-- A script with other names, printed with the fewest separators. -/
def rename (src : Source) (tree : ParseNode) (variables properties : Bool) : Source := Id.run do
  let units := src.toArray
  let ts := tokens tree
  let rs := roles tree
  let texts := ts.map (tokenText units)
  let bound : NameSet := .ofList (boundOnto units [] tree)
  let mut quoted : NameSet := {}
  let mut vars : Std.HashMap (Array Nat) Nat := {}
  let mut props : Std.HashMap (Array Nat) Nat := {}
  let mut hidden : Std.HashMap (Array Nat) Nat := {}
  let mut free : NameSet := {}
  for i in [0:ts.size] do
    let t := texts[i]!
    match rs[i]! with
    | .variable | .binding => if bound.contains t then vars := vars.insert t (vars.getD t 0 + 1) else free := free.insert t
    | .property => props := props.insert t (props.getD t 0 + 1)
    | .both =>
      props := props.insert t (props.getD t 0 + 1)
      if bound.contains t then vars := vars.insert t (vars.getD t 0 + 1) else free := free.insert t
    | .privateName => hidden := hidden.insert t (hidden.getD t 0 + 1)
    | .other => if t[0]? == some 0x22 || t[0]? == some 0x27 || t[0]? == some 0x60 || t[0]? == some 0x7D then quoted := wordsOf t quoted
  let standard := standardNames
  let kept := props.toList.filter fun (p, _) => standard.contains p || quoted.contains p
  let ownProps := props.filter fun p _ => !(standard.contains p || quoted.contains p)
  let ownVars := vars.filter fun v _ => !(reserved.contains v || quoted.contains v)
  let keptVars := vars.toList.filter fun (v, _) => reserved.contains v || quoted.contains v
  let toVar : Names := if variables then assign (byCount ownVars) ((reserved.insertMany free.toList).insertMany (keptVars.map (·.1))) else {}
  let toProp : Names := if properties then assign (byCount ownProps) (standard.insertMany (kept.map (·.1))) else {}
  let bare := hidden.fold (init := ({} : Std.HashMap (Array Nat) Nat)) fun m p n => m.insert (p.extract 1 p.size) n
  let toHidden : Names := if variables then assign (byCount bare) (.ofList [unitsOf "constructor"]) else {}
  let mut out : Array (Token × Array Nat) := #[]
  for i in [0:ts.size] do
    let t := texts[i]!
    let k := ts[i]!
    match rs[i]! with
    | .variable | .binding => out := out.push (k, toVar.getD t t)
    | .property => out := out.push (k, toProp.getD t t)
    | .privateName => let b := t.extract 1 t.size; out := out.push (k, #[0x23] ++ toHidden.getD b b)
    | .both =>
      let v := toVar.getD t t
      let p := toProp.getD t t
      if v == p then out := out.push (k, v)
      else out := ((out.push (k, p)).push ({ k with alone := false }, #[0x3A])).push (k, v)
    | .other => out := out.push (k, t)
  return printTexts out

end Minify.Search
