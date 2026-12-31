import Minify.Syntax.Parse

/-!
# The check

Whether the tree of the printed text is the one a transformation claimed (spec 050 FR7). Here, the
claim of T1 (spec 040 FR2): the same tree as the input's, but for the positions, with the same text
for every token, where a semicolon may be one that §12.10.1 inserts in one text and written in the
other. What follows from it for the machine is `check_sound` of spec 050 FR7, which is not proved yet.
-/

namespace Minify.Syntax

open Ecma

/-- Whether a terminal of the input, from `a` to `b`, and one of the output, from `a'` to `b'`, have the
same text, or are both semicolons, written or inserted. -/
def sameTerminal (src out : Array Nat) (a b a' b' : Nat) : Bool :=
  let t := src.extract a b
  let t' := out.extract a' b'
  t == t' || ((t.isEmpty || t == #[0x3B]) && (t'.isEmpty || t' == #[0x3B]))

mutual
/-- Whether two trees are the same but for the positions, with the same text for each terminal. -/
def sameTree (src out : Array Nat) : ParseNode → ParseNode → Bool
  | .absent, .absent => true
  | .term a b, .term a' b' => sameTerminal src out a b a' b'
  | .node i a p s _ _ ks cs, .node i' a' p' s' _ _ ks' cs' =>
    Nat.beq i i' && Nat.beq a a' && Nat.beq p p' && s == s' &&
      sameTrees src out ks ks' && sameTrees src out cs cs'
  | _, _ => false
/-- `sameTree` for lists of trees. -/
def sameTrees (src out : Array Nat) : List ParseNode → List ParseNode → Bool
  | [], [] => true
  | a :: as, b :: bs => sameTree src out a b && sameTrees src out as bs
  | _, _ => false
end

/-- The check of T1's claim for an input with the tree `t`: `out` is a script with the same tree. -/
def checkAgainst (src : Source) (t : ParseNode) (out : Source) : Bool :=
  match parseScript out with
  | .ok t' => sameTree src.toArray out.toArray t t'
  | .error _ => false

/-- The check of T1's claim: both are scripts, with the same tree. -/
def checkText (src out : Source) : Bool :=
  match parseScript src with
  | .ok t => checkAgainst src t out
  | .error _ => false

end Minify.Syntax
