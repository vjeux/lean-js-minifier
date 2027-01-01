import Minify.Syntax.Parse
import Minify.Syntax.Print
import Minify.Syntax.Read

/-!
# Whether a view lost anything

`sameMeaning` compares two trees of the grammar without going through the view, so it finds what the view forgets and what the printer gets wrong (spec 050 FR2). It leaves out what says
nothing: parentheses, the way in which a literal is written, commas at the end of a list, and the forms that stand for each other, as `{a}` and `{a: a}`.
-/

namespace Minify.Syntax

open Ecma

/-- A tree without what says nothing. -/
inductive Sketch where
  | leaf (s : String)
  | node (alt : Name) (strict : Bool) (kids : List Sketch)
deriving BEq, Inhabited

namespace Sketch

/-- Alternatives that say the same. -/
def sameAs : List (Name × Name) := [
  (n%"ArrayLiteral.3", n%"ArrayLiteral.2"), (n%"ObjectLiteral.3", n%"ObjectLiteral.2"), (n%"FormalParameters.4", n%"FormalParameters.3"), (n%"Arguments.3", n%"Arguments.2"),
  (n%"NamedImports.3", n%"NamedImports.2"), (n%"NamedExports.3", n%"NamedExports.2"),
  (n%"ObjectBindingPattern.4", n%"ObjectBindingPattern.3"), (n%"ArrayBindingPattern.3", n%"ArrayBindingPattern.2"),
  (n%"ObjectAssignmentPattern.4", n%"ObjectAssignmentPattern.3"), (n%"ArrayAssignmentPattern.3", n%"ArrayAssignmentPattern.2"),
  (n%"NewExpression.2", n%"MemberExpression.7")]

def text (us : Units) : String := "s " ++ ",".intercalate (us.map toString)

def literal (src : Array Nat) (n : ParseNode) : String :=
  let us := (src.extract n.start n.stop).toList
  let inner := (us.drop 1).dropLast
  match n.nonterminal with
  | n%"IdentifierName" | n%"PrivateIdentifier" => "n " ++ (nameOf us).getD "?"
  | n%"StringLiteral" => text ((unescaped false inner).getD [])
  | n%"NoSubstitutionTemplate" => text ((unescaped true (rawText inner)).getD inner)
  | n%"NumericLiteral" => match numberOf us with
    | some (.num x) => s!"d {x.toBits}"
    | some (.big n) => s!"b {n}"
    | _ => "d inf"
  | n%"TemplateHead" | n%"TemplateMiddle" | n%"TemplateTail" =>
    let inner := rawText ((us.drop 1).reverse.drop (if n.nonterminal == n%"TemplateTail" then 1 else 2)).reverse
    "t " ++ text ((unescaped true inner).getD inner)
  | _ => "r " ++ Source.toText us

/-- The name of a property, whether it is an identifier, a String or a number. -/
def keyOf (src : Array Nat) (n : ParseNode) : Option String :=
  let k := Read.down isTokenNonterminal n
  match k.nonterminal with
  | n%"IdentifierName" | n%"StringLiteral" | n%"NumericLiteral" => match (Read.key src k).toOption with
    | some (.name x) => some ("k " ++ x)
    | some (.computed (.str us)) => some ("k " ++ text us)
    | _ => none
  | _ => none

mutual
partial def of (src : Array Nat) (n : ParseNode) : Sketch :=
  match n with
  | .absent | .term .. => leaf "-"
  | .node _ alt _ strict _ _ ks cs =>
    if isTokenNonterminal n.nonterminal then leaf (literal src n) else
    match alt, ks, cs with
    | n%"CoverParenthesizedExpressionAndArrowParameterList.1", _, [c] => match c.kids with
      | [_, e, _] => if Nat.beq c.nonterminal n%"ParenthesizedExpression" then of src e else of src c
      | _ => of src c
    | _, _, [c] => of src c
    | n%"PropertyName.1", [k], _ => match keyOf src k with
      | some k => leaf k
      | none => of src k
    | n%"PropertyDefinition.3", [k, _, e], _ => pair src strict (keyOf src k) k (of src e)
    | n%"PropertyDefinition.1", [x], _ =>
      let x := of src x
      match x with
      | leaf "n __proto__" => .node n%"own __proto__" strict []
      | leaf s => .node n%"pair" strict [leaf ("k " ++ (s.drop 2).toString), x]
      | x => x
    | n%"BindingProperty.1", [b], _ | n%"AssignmentProperty.1", b :: _, _ =>
      let b := if Nat.beq alt n%"AssignmentProperty.1" then n else b
      let x := literal src (Read.down isTokenNonterminal (b.kids.headD .absent))
      .node n%"pair" strict [leaf ("k " ++ (x.drop 2).toString), .node n%"bound" strict (b.kids.map (of src))]
    | n%"BindingProperty.2", [k, _, e], _ | n%"AssignmentProperty.2", [k, _, e], _ =>
      let e := Read.down (fun nt => [n%"SingleNameBinding", n%"BindingElement", n%"AssignmentElement"].any (Nat.beq nt)) e
      let e := if Nat.beq e.alt n%"BindingElement.1" then e.kids.headD .absent else e
      pair src strict (keyOf src k) k (.node n%"bound" strict (e.kids.map (of src)))
    | n%"ConciseBody.2", [_, b, _], _ | n%"AsyncConciseBody.2", [_, b, _], _ =>
      match Read.itemsOf src b with
      | [s] =>
        let s := Read.down (fun _ => false) s
        match s.alt, s.kids with
        | n%"ReturnStatement.2", [_, e, _] => of src e
        | _, _ => .node n%"body" strict (kids src ks)
      | _ => .node n%"body" strict (kids src ks)
    | n%"ArrowFormalParameters.1", [_, ps, _], _ =>
      let p := Read.down (fun nt => Nat.beq nt n%"SingleNameBinding") ps
      match p.alt, p.kids with
      | n%"SingleNameBinding.1", [x, .absent] => of src x
      | _, _ => .node alt strict (kids src ks)
    | n%"FormalParameters.4", [ps, _], _ => of src ps
    | n%"BindingIdentifier.2", _, _ | n%"IdentifierReference.2", _, _ | n%"LabelIdentifier.2", _, _ => leaf "n yield"
    | n%"BindingIdentifier.3", _, _ | n%"IdentifierReference.3", _, _ | n%"LabelIdentifier.3", _, _ => leaf "n await"
    | n%"AsyncArrowFunction.2", [h, _, b], _ =>
      let ps := match h.covers with
        | [c] => of src (c.kids.getD 1 .absent)
        | _ => leaf "?"
      .node n%"AsyncArrowFunction.1" strict [ps, of src b]
    | n%"ClassElementList.2", [es, e], _ => if Nat.beq e.alt n%"ClassElement.6" then of src es else .node alt strict (kids src ks)
    | n%"ClassBody.1", [e], _ | n%"ClassElementList.1", [e], _ => if Nat.beq e.alt n%"ClassElement.6" then leaf "-" else of src e
    | n%"MemberExpression.7", _, _ | n%"NewExpression.2", _, _ =>
      .node n%"new" strict ((kids src ks).filter fun | .leaf "-" => false | .node a _ _ => !Nat.beq a n%"Arguments.1" | _ => true)
    | _, [k], _ => match k with
      | .node .. => of src k
      | _ => .node alt strict []
    | _, _, _ =>
      let alt := ((sameAs.find? (Nat.beq alt ·.1)).map (·.2)).getD alt
      .node alt strict (kids src ks)
partial def pair (src : Array Nat) (strict : Bool) (name : Option String) (k : ParseNode) (v : Sketch) : Sketch :=
  .node n%"pair" strict [match name with | some k => leaf k | none => of src k, v]
/-- The children that aren't tokens. What isn't there at the end of a list is left out. -/
partial def kids (src : Array Nat) (ks : List ParseNode) : List Sketch :=
  let ks := (ks.filter fun | .term .. => false | _ => true).map (of src)
  (ks.reverse.dropWhile fun | .leaf "-" => true | _ => false).reverse
end

/-- Where two sketches differ first, for a report. -/
partial def difference : Sketch → Sketch → Option String
  | leaf a, leaf b => if a == b then none else some s!"{a} and {b}"
  | node a s ks, node b t ls =>
    if !Nat.beq a b then some s!"{Read.altText a} and {Read.altText b}"
    else if s != t then some s!"strictness of {Read.altText a}"
    else if ks.length != ls.length then some s!"the parts of {Read.altText a}"
    else (ks.zip ls).findSome? fun (k, l) => difference k l
  | leaf a, node b _ _ => some s!"{a} and {Read.altText b}"
  | node a _ _, leaf b => some s!"{Read.altText a} and {b}"

end Sketch

/-- Where two texts with these trees say something else, if they do. -/
def differenceIn (src : Source) (tree : ParseNode) (src' : Source) (tree' : ParseNode) : Option String :=
  (Sketch.of src.toArray tree).difference (Sketch.of src'.toArray tree')

end Minify.Syntax
