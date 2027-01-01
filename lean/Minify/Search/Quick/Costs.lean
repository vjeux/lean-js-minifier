import Minify.Search.Quick.Start

/-!
# A quick evaluator: what the machine would take

The output may do an eighth more than the given script at most, counted in steps of the machine (spec 040 FR6). That count is made for the scripts that the check is asked
about. The search has to know before, so each thing that a script does has a price here, which was measured: with a script that does it once in a listener, and one that
doesn't. The sum is right within some percent.
-/

namespace Minify.Search.Quick

open Facts.Syntax

/-- The prices of a page with events, where the machine takes every step, and those of the page that only prints. -/
def everyStep : Prices :=
  { letter := 11, read := 75, assign := 105, environment := 10, readOfScript := 75, assignOfScript := 105, write := 195, writeAt := 270, change := 265, arguments := 235, strictArguments := 170, argument := 735, missing := 385, ofText := 300, textLength := 330, length := 200, blockOf := 30, inLoop := 100 }
def someAtOnce : Prices :=
  { letter := 0, read := 12, assign := 32, environment := 0, readOfScript := 60, assignOfScript := 95, write := 25, writeAt := 30, change := 75, arguments := 20, strictArguments := 20, argument := 370, missing := 150, ofText := 0, textLength := 140, length := 65, blockOf := 15, inLoop := 60 }

/-- How many letters a name has after the first one. The standard puts a name together letter by letter, each time that it is read. -/
def moreLetters (x : String) : Nat := x.length - 1

/-- The same for the name of a property. -/
def lettersOf : Facts.Syntax.Key → Nat
  | .name x | .hidden x => moreLetters x
  | .computed _ => 0

def costOfBinary : BinaryOp → Nat
  | .eq | .ne | .same | .notSame => 10
  | .and | .or | .coalesce => 10
  | .add => 50
  | .instanceOf => 190
  | .isIn => 30
  | .bitAnd | .bitOr | .bitXor | .shl | .sar | .shr => 80
  | _ => 60

/-- What an expression costs without its parts, where it isn't about a variable. -/
def costOfExpr (c : Prices) : Expr → Nat
  | .num _ | .bool _ | .null | .big _ => 16
  | .str s => 8 + 8 * s.length
  | .this => 40
  | .regex _ => 400
  | .template ts _ => 16 + 20 * ts.length + 9 * (ts.map (·.length)).sum
  | .tagged .. => 600
  | .array is => 60 + 229 * is.length
  | .object ps => 34 + 77 * ps.length + c.letter * (ps.map fun | .value k _ | .method k _ _ => lettersOf k | .spread _ => 0).sum
  | .func f => if f.arrow then 150 else 247
  | .class_ c => 700 + 330 * c.elements.length
  | .unary .delete _ => 80
  | .unary op _ => if op == .not || op == .typeof || op == .void then 12 else 30
  | .update _ _ (.member _ _ k) => c.change + 10 + c.letter * lettersOf k
  | .binary op _ _ => costOfBinary op
  | .assign none (.target (.member _ _ (.computed _))) _ => c.writeAt
  | .assign none (.target (.member _ _ k)) _ => c.write + c.letter * lettersOf k
  | .assign none (.object ps _) _ => 60 + 90 * ps.length + c.letter * (ps.map fun | .mk k _ _ => lettersOf k).sum
  | .assign none (.array ps _) _ => 300 + 330 * ps.length
  | .assign (some op) (.target (.member _ _ k)) _ => c.change + c.letter * lettersOf k + costOfBinary op
  | .cond .. => 10
  | .seq es => 12 * (es.length - 1)
  | .member _ _ (.name "length") => c.length
  | .member _ _ k => 95 + c.letter * lettersOf k
  | .call _ _ as => 15 + 10 * as.length
  | .new _ as => 115 + 10 * as.length
  | _ => 20

/-- Functions of the standard: what a call costs, and how much more for each element of the list that it is called on. -/
def nativePrices : List (String × Nat × Nat) := [
  ("Array.prototype.push", 700, 0), ("Array.prototype.pop", 450, 0), ("Array.prototype.shift", 400, 300), ("Array.prototype.unshift", 700, 350), ("Array.prototype.splice", 700, 300),
  ("Array.prototype.indexOf", 200, 90), ("Array.prototype.includes", 200, 90), ("Array.prototype.join", 170, 60), ("Array.prototype.slice", 300, 400), ("Array.prototype.concat", 900, 500),
  ("Array.prototype.map", 350, 250), ("Array.prototype.forEach", 60, 100), ("Array.prototype.filter", 300, 400), ("Array.prototype.some", 60, 110), ("Array.prototype.every", 60, 110),
  ("Array.prototype.find", 60, 110), ("Array.prototype.findIndex", 60, 110), ("Array.prototype.reduce", 150, 110), ("Array.prototype.sort", 100, 60), ("Array.prototype.reverse", 150, 300),
  ("Array.prototype.fill", 150, 200), ("Array.prototype.flat", 400, 500), ("Array.prototype.flatMap", 400, 600), ("Array.isArray", 120, 0), ("Array.from", 700, 700),
  ("String", 135, 0), ("button.set textContent", 60, 0), ("Object.is", 80, 0), ("Map", 100, 0), ("Set", 100, 0), ("String.prototype.split", 270, 0), ("button.addEventListener", 300, 0), ("document.getElementById", 250, 0), ("print", 200, 0)]

def prices : Array (Nat × Nat) := natives.map fun n => match nativePrices.find? (·.1 == n.name) with
  | some (_, p) => p
  | none => if n.name.startsWith "Math." then (150, 0) else if n.name.startsWith "String.prototype." then (250, 0) else if n.name.startsWith "Object." then (600, 0)
    else if n.name.startsWith "Map.prototype." || n.name.startsWith "Set.prototype." then (110, 0) else (400, 0)

/-- What a call of a function of the standard costs. -/
def costOfNative {σ : Type} (s : State σ) (id : Nat) (this : Value) (_args : Array Value) : M σ Nat := do
  let (fixed, each) := prices[id]!
  if each == 0 then return fixed
  match this with
  | .obj i => match (← s.heap.get)[i]!.kind with
    | .array es => return fixed + each * es.size
    | _ => return fixed + each
  | _ => return fixed + each

end Minify.Search.Quick
