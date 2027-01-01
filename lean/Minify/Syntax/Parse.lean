import Minify.Source
import EcmaParse.Es2026.AnnexB.Parser

/-!
# Parsing

A source is parsed as a `Script` by lean-web's parser with Annex B, the grammar of browsers
(spec 050 FR1). The tree it gives is the parse of the text by the standard's grammar, and the only
one (lean-web's `EcmaParse.Parse.sound`).
-/

namespace Minify.Syntax

open Ecma EcmaParse

/-- The tree of a script, or why there is none. -/
def parseScript (src : Source) : Except ParseFailure ParseNode :=
  Es2026.AnnexB.edition.ops.parse n%"Script" 0 false src

/-- The tree of a module, or why there is none. -/
def parseModule (src : Source) : Except ParseFailure ParseNode :=
  Es2026.AnnexB.edition.ops.parse n%"Module" 0 true src

/-- A token of a tree. A semicolon that §12.10 inserted has `start = stop`. -/
structure Token where
  start : Nat
  stop : Nat
  /-- The nonterminal whose alternative has this token on its right-hand side. -/
  parent : Name
  /-- Whether that right-hand side is this token and nothing else, as `;` is in an |EmptyStatement|. -/
  alone : Bool
deriving Repr, Inhabited

/-- The nonterminals of the lexical grammar that the syntactic grammar uses as tokens (lean-web's
`EcmaParse.Es2026.lexicalGoals`): a node of one is a token, and its children are characters. -/
def isTokenNonterminal (nt : Name) : Bool :=
  [n%"IdentifierName", n%"PrivateIdentifier", n%"NullLiteral", n%"BooleanLiteral",
    n%"NumericLiteral", n%"StringLiteral", n%"RegularExpressionLiteral", n%"NoSubstitutionTemplate",
    n%"TemplateHead", n%"TemplateMiddle", n%"TemplateTail"].any (Nat.beq nt)

/-- Whether a list has one element. -/
def isSingle : List ParseNode → Bool
  | [_] => true
  | _ => false

mutual
/-- The tokens of a tree in the order of the text, behind those of `acc`. Covered nodes are the same
text parsed again, so only the children are walked. -/
def tokensOnto (parent : Name) (alone : Bool) (acc : Array Token) : ParseNode → Array Token
  | .absent => acc
  | .term a b => acc.push { start := a, stop := b, parent, alone }
  | .node _ alt _ _ x y ks _ =>
    match isTokenNonterminal (ParseNode.lhs 8 alt) with
    | true => acc.push { start := x, stop := y, parent, alone }
    | false => tokensOntoList (ParseNode.lhs 8 alt) (isSingle ks) acc ks
/-- `tokensOnto` for a list of trees. -/
def tokensOntoList (parent : Name) (alone : Bool) (acc : Array Token) : List ParseNode → Array Token
  | [] => acc
  | k :: ks => tokensOntoList parent alone (tokensOnto parent alone acc k) ks
end

/-- The tokens of a tree, in the order of the text. -/
def tokens (t : ParseNode) : Array Token := tokensOnto 0 false #[] t

end Minify.Syntax
