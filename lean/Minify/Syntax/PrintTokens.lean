import Minify.Syntax.Parse

/-!
# Printing the tokens of a tree

The text of transformation T1 (spec 040 FR2): the tokens of the input's tree, as they are, with the
shortest separators between them (spec 050 FR3). The printer is not trusted: whatever it prints is
parsed again and compared with the input's tree (`Minify.Syntax.checkText`), and an output that is not
the same tree is not used.
-/

namespace Minify.Syntax

open Ecma

/-- An ASCII digit. -/
def isDigit (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x39

/-- A code unit that can be part of a name or of a number, so that two of them side by side would
be read as one token: ASCII letters and digits, `$`, `_`, the `\` of an escape, and everything that
is not ASCII, to be safe. -/
def isWordUnit (c : Nat) : Bool :=
  isDigit c || (0x41 ≤ c && c ≤ 0x5A) || (0x61 ≤ c && c ≤ 0x7A) ||
    c == 0x24 || c == 0x5F || c == 0x5C || 0x80 ≤ c

/-- A decimal integer without a fraction or an exponent (`12`, `1_000`, `08`): a `.` right behind it
would be read as its fraction. Behind an octal one such as `010` it would not. -/
def isPlainInteger (t : Array Nat) : Bool :=
  !t.isEmpty && t.all (fun c => isDigit c || c == 0x5F) &&
    !(t.size > 1 && t[0]! == 0x30 && t.all (· ≤ 0x37))

/-- Whether the token `a` and what follows it, `b` and then `c`, would be read as other tokens without
a space behind `a` (spec 050 FR3). -/
def needsSpace (a b c : Array Nat) : Bool :=
  match a.back?, b[0]? with
  | some x, some y =>
    -- two words, or a number and a word
    (isWordUnit x && isWordUnit y) ||
    -- `1 .x`, and `1. in x`
    (isPlainInteger a && y == 0x2E) ||
    (x == 0x2E && isDigit a[0]! && isWordUnit y) ||
    -- `a+ ++b`, `a- -b`
    (x == 0x2B && y == 0x2B) || (x == 0x2D && y == 0x2D) ||
    -- a comment: `a/ /b/`
    (a == #[0x2F] && (y == 0x2F || y == 0x2A)) ||
    -- the flags of a regular expression: `/a/ in x`
    (x == 0x2F && a.size > 1 && isWordUnit y) ||
    -- a comment of HTML (§B.1.1): `a< !--b`
    (a == #[0x3C] && b == #[0x21] && c == #[0x2D, 0x2D])
  | _, _ => false

/-- Whether a semicolon of the tree can be left out because §12.10.1 puts it back: at the end of a
statement right before a `}` or the end of the text, and behind a `do`-`while` statement. One that is a
statement or a class element by itself is never inserted. -/
def isOmittable (t : Token) (next : Option (Array Nat)) : Bool :=
  !t.alone &&
    match next with
    | none => true
    | some n => n == #[0x7D] || (Nat.beq t.parent n%"DoWhileStatement" && n != #[0x3B])

/-- The text of a token; `;` for a semicolon that §12.10.1 inserted. -/
def tokenText (src : Array Nat) (t : Token) : Array Nat :=
  if t.start == t.stop then #[0x3B] else src.extract t.start t.stop

/-- Tokens, each with its text, with the shortest separators between them. -/
def printTexts (ts : Array (Token × Array Nat)) : Source := Id.run do
  let mut kept : Array (Array Nat) := #[]
  for i in [0:ts.size] do
    let (t, text) := ts[i]!
    unless text == #[0x3B] && isOmittable t (ts[i+1]?.map (·.2)) do
      kept := kept.push text
  let mut out : Array Nat := #[]
  for i in [0:kept.size] do
    let text := kept[i]!
    out := out ++ text
    if needsSpace text (kept[i+1]?.getD #[]) (kept[i+2]?.getD #[]) then
      out := out.push 0x20
  return out.toList

/-- The tokens of a tree as they are, with the shortest separators between them. -/
def printTokens (src : Source) (tree : ParseNode) : Source :=
  let units := src.toArray
  printTexts ((tokens tree).map fun t => (t, tokenText units t))

end Minify.Syntax
