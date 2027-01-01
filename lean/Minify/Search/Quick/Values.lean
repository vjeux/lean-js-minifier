import Facts.Syntax.Literals
import Minify.Search.Quick.Elements
import Std.Data.HashMap

/-!
# A quick evaluator: values, objects and conversions

The search needs to know of thousands of scripts whether they show what the given one shows (spec 040 FR4). The machine of lean-web is exact and slow, so wrong proposals
are thrown out here first. This evaluator knows a large part of ECMA-262 and is careful about the rest: where it doesn't know an answer, it says so and stops. Nothing is
believed of what it says. Whatever the minifier returns has passed the check of the machine.
-/

namespace Minify.Search.Quick

open Facts.Syntax
open Facts (Source)

inductive Value where
  | undef
  | null
  | bool (b : Bool)
  | num (x : Float)
  | str (s : String)
  | big (n : Int)
  | obj (i : Nat)
  | sym (i : Nat)
  /-- No value: a hole of an array, a variable before its declaration, what `?.` skipped. -/
  | none
deriving Inhabited

inductive Key where
  | str (s : String)
  | sym (i : Nat)
deriving BEq, Hashable, Inhabited

structure Property where
  /-- The value, or the getter. `none` is a value that isn't known: the standard has the property, and this evaluator hasn't. -/
  value : Value := .undef
  setter : Value := .undef
  isAccessor : Bool := false
  writable : Bool := true
  enumerable : Bool := true
  configurable : Bool := true
deriving Inhabited

/-- The properties of an object in their order. -/
structure Table where
  items : Array (Key × Property) := #[]
  /-- Where each stands, when there are many. -/
  index : Std.HashMap Key Nat := {}
deriving Inhabited

namespace Table

def few : Nat := 8

def scan (items : Array (Key × Property)) (k : Key) (i : Nat) : Option Nat :=
  if h : i < items.size then if items[i].1 == k then some i else scan items k (i + 1) else none
termination_by items.size - i

def find? (t : Table) (k : Key) : Option Nat := if t.items.size ≤ few then scan t.items k 0 else t.index[k]?

def get? (t : Table) (k : Key) : Option Property := (t.find? k).bind fun i => (t.items[i]?).map (·.2)

def set (t : Table) (k : Key) (p : Property) : Table :=
  match t.find? k with
  | some i => { t with items := t.items.set! i (k, p) }
  | none =>
    let n := t.items.size
    if n < few then { t with items := t.items.push (k, p) }
    else if n == few then
      let items := t.items.push (k, p)
      { items, index := items.zipIdx.foldl (fun m (x, i) => m.insert x.1 i) {} }
    else { items := t.items.push (k, p), index := t.index.insert k n }

def erase (t : Table) (k : Key) : Table :=
  let items := t.items.filter fun (k', _) => k' != k
  { items, index := if items.size ≤ few then {} else items.zipIdx.foldl (fun m (x, i) => m.insert x.1 i) {} }

def ofList (ps : List (Key × Property)) : Table := ps.foldl (fun t (k, p) => t.set k p) {}

end Table

/-- What a Map or a Set looks for. Numbers are compared by value, with one zero and one NaN. -/
inductive Same where
  | undef | null | bool (b : Bool) | num (bits : UInt64) | str (s : String) | big (n : Int) | obj (i : Nat) | sym (i : Nat)
deriving BEq, Hashable, Inhabited

def sameOf : Value → Same
  | .undef | .none => .undef
  | .null => .null
  | .bool b => .bool b
  | .num x => .num (if x == 0 then 0 else if x.isNaN then 1 else x.toBits)
  | .str s => .str s
  | .big n => .big n
  | .obj i => .obj i
  | .sym i => .sym i

/-- The entries of a Map or a Set in their order. Those that are deleted have the key `none`. -/
structure Entries where
  items : Array (Value × Value) := #[]
  index : Std.HashMap Same Nat := {}
deriving Inhabited

/-- A function of the script: its code, and the frames that it sees. -/
structure Closure where
  code : Nat
  env : List Nat
  /-- The object whose prototype `super` means. -/
  home : Value := .undef
  isConstructor : Bool := false
  isClass : Bool := false
  isDerived : Bool := false
  /-- The code that makes the fields of an object of the class. -/
  fields : Option Nat := none
  /-- What its `name` is, where that is known, and its `length`. -/
  name : Option String := none
  length : Nat := 0
deriving Inhabited

/-- What an iterator goes through. -/
inductive Source where
  | values (o : Nat) | keys (o : Nat) | entries (o : Nat)
  | text (s : String)
  /-- Parts of a Map or a Set. -/
  | mapValues (o : Nat) | mapKeys (o : Nat) | mapEntries (o : Nat)
  | list (vs : Array Value)
deriving Inhabited

/-- What stands in front of an error in the list of what was shown. -/
def ofAnError : String := "\x00error "

inductive Kind where
  | plain
  | array (es : Array Value)
  | func (f : Closure)
  | native (id : Nat)
  | bound (f this : Value) (args : Array Value)
  /-- Who made it: the engine, or the script, which gave it a message or none. -/
  | error (made : Option (Option String))
  | map (m : Entries)
  | set (m : Entries)
  | weak (m : Entries)
  | box (v : Value)
  | iter (s : Source) (next : Nat)
  | promise (id : Nat)
  /-- What `new Promise` gives its function: it fulfills the promise, or rejects it. -/
  | settler (promise : Nat) (isResolve : Bool)
  | generator (id : Nat)
  /-- A regular expression. Where it goes on, `lastIndex`, is one of its properties. -/
  | regexp (source flags : String)
  /-- A Date, in milliseconds since 1970, or NaN. -/
  | date (t : Float)
  /-- An ArrayBuffer. -/
  | buffer (bytes : ByteArray)
  /-- A typed array: its elements are in a buffer, from a byte on. -/
  | view (type : ElementType) (buffer start length : Nat)
  /-- An object of the page, of which only some properties are known. -/
  | host (name : String)
deriving Inhabited

/-- Engines have more on built-in objects than the standard says, and where a script asks for that, the machine stops (`Run/BuiltIns.lean`). So it isn't known here,
either. This says which names of an object are concerned. -/
inductive Guard where
  /-- An object that the script has made, or one of the standard that isn't on the list there. -/
  | none
  /-- `Object.prototype`: none of its names, but all of them together aren't known. -/
  | plain
  /-- `Math` and `Map`: every name that the standard doesn't know. -/
  | shared
  /-- `Map.prototype`: the same. -/
  | prototype
  /-- `Error.prototype`: what engines say of an error. -/
  | errors
  /-- `Function.prototype`: who called the function, and with what. -/
  | functions
deriving BEq, Inhabited

/-- Names that the steps of the standard ask for. No engine has more of these. -/
def namesOfTheSteps : List String := ["then", "toJSON", "next", "return", "throw", "length", "prototype", "cause", "raw"]

/-- Names that engines do have on built-in objects. -/
def namesOfEngines : List String := ["captureStackTrace", "prepareStackTrace", "stackTraceLimit", "toSource", "BYTES_PER_ELEMENT", "parse", "pause", "wake", "cleanupSome", "sumPrecise",
  "dispose", "asyncDispose", "allKeyed", "allSettledKeyed", "zip", "zipKeyed", "chunks", "windows", "includes", "join", "toTemporalInstant", "input", "$_", "lastMatch", "$&", "lastParen",
  "$+", "leftContext", "$`", "rightContext", "$'", "multiline", "$*", "$1", "$2", "$3", "$4", "$5", "$6", "$7", "$8", "$9"]

/-- What an engine gives an error. -/
def namesOfErrors : List String := ["message", "stack", "fileName", "lineNumber", "columnNumber", "line", "column", "sourceURL", "toSource"]

/-- Whether an engine may have a property of that name where the standard has none. An index or a Symbol is never one. -/
def isOpen (k : Key) : Bool := match k with
  | .str s =>
    let isNumber := (s.toList.all fun c => "0123456789.-+eInfinityNaN".toList.contains c) && !["a", "e", "f", "i", "n", "t", "y"].any fun c => s.startsWith c
    !isNumber && !s.startsWith "\x00" && !namesOfTheSteps.contains s
  | _ => false

/-- Whether a name is one that only engines know there, if the standard has it or not. -/
def Guard.hides (g : Guard) (k : Key) : Bool := match g, k with
  | .errors, .str s => namesOfErrors.contains s
  | .functions, .str s => s == "caller" || s == "arguments"
  | _, _ => false

def Guard.isOpen (g : Guard) (k : Key) : Bool := (g == .shared || g == .prototype) && Quick.isOpen k

structure Obj where
  proto : Option Nat
  kind : Kind := .plain
  props : Table := {}
  /-- 0: as new, 1: no more properties, 2: sealed, 3: frozen. -/
  level : Nat := 0
  guard : Guard := .none
deriving Inhabited

/-- Why a run stops before its end. -/
inductive Exc where
  | thrown (v : Value)
  /-- This evaluator can't say how it goes on. -/
  | unknown (why : String)
  | fuel
deriving Inhabited

abbrev M (σ : Type) := EST Exc σ

/-- The objects that are there from the start, by their places. -/
inductive Known where
  | objectProto | functionProto | arrayProto | stringProto | numberProto | booleanProto | symbolProto | bigintProto | iteratorProto | arrayIteratorProto | mapProto | setProto
  | generatorProto | weakMapProto | weakSetProto | promiseProto | regexpProto | dateProto | arrayBufferProto | dataViewProto | typedArrayProto
  | int8Proto | uint8Proto | uint8ClampedProto | int16Proto | uint16Proto | int32Proto | uint32Proto | float32Proto | float64Proto | bigInt64Proto | bigUint64Proto
  | errorProto | typeErrorProto | rangeErrorProto | referenceErrorProto | syntaxErrorProto | evalErrorProto | uriErrorProto
deriving Repr, DecidableEq

def Known.at (k : Known) : Nat := k.ctorIdx

/-- What a part of a script was each time: the different values that it had, where they are four at most and no objects. -/
inductive Seen where
  | never
  | few (vs : Array Value)
  | many
deriving Inhabited

/-- What some things cost in steps of the machine. On the page that only prints, it takes some of them at once (`Costs.lean`). -/
structure Prices where
  /-- Each letter of a name after the first one. -/
  letter : Nat
  /-- The value of a variable of a function or a block, a new value for one, and each environment on the way to it. Then the same for the script's own variables that
  aren't properties of the global object. -/
  read : Nat
  assign : Nat
  environment : Nat
  readOfScript : Nat
  assignOfScript : Nat
  /-- A value for a property, by its name and by what is computed, and one that depends on the old one. -/
  write : Nat
  writeAt : Nat
  change : Nat
  /-- The `arguments` of a function that isn't strict, and of one that is, what each of them costs in the first kind, and a parameter that gets none. -/
  arguments : Nat
  strictArguments : Nat
  argument : Nat
  missing : Nat
  /-- A property of a String, and the length of one. -/
  ofText : Nat
  textLength : Nat
  length : Nat
  /-- A block with variables of its own. -/
  blockOf : Nat
  /-- Of 100, how much the condition and the step of a loop cost there. -/
  inLoop : Nat
deriving Inhabited

inductive Status where
  | pending | fulfilled | rejected
deriving BEq, Inhabited

structure PromiseState (σ : Type) where
  status : Status := .pending
  value : Value := .undef
  /-- Somebody has decided what becomes of it. -/
  isDecided : Bool := false
  isHandled : Bool := false
  /-- What is done when it is fulfilled, and when it is rejected. -/
  waiting : Array ((Value → M σ Unit) × (Value → M σ Unit)) := #[]

instance {σ : Type} : Inhabited (PromiseState σ) := ⟨{}⟩

/-- How a generator goes on. -/
inductive Resume where
  | next (v : Value)
  | throw_ (v : Value)
  | return_ (v : Value)

/-- How a part of a generator stops. What comes after a `yield` is kept with the generator. -/
inductive Pause where
  | yielded (v : Value)
  | finished (v : Value)
deriving Inhabited

inductive Phase where
  | waiting | running | finished
deriving BEq, Inhabited

/-- The state of a run. -/
structure State (σ : Type) where
  heap : ST.Ref σ (Array Obj)
  frames : ST.Ref σ (Array (Array Value))
  out : ST.Ref σ (Array String)
  fuel : ST.Ref σ Nat
  /-- How many calls are open. -/
  depth : ST.Ref σ Nat
  symbols : ST.Ref σ (Array (Option String))
  /-- The Symbols that `Symbol.for` has made, by their keys. -/
  registry : ST.Ref σ (Array (String × Nat))
  listeners : ST.Ref σ (Array Value)
  jobs : ST.Ref σ (Array (M σ Unit))
  promises : ST.Ref σ (Array (PromiseState σ))
  /-- Promises that were rejected and have no handler yet, each with what there was to say of its value then, if that is known. -/
  rejected : ST.Ref σ (Array (Nat × Option String))
  generators : ST.Ref σ (Array (Phase × (Resume → M σ Pause)))
  /-- The variables that no declaration makes, but an assignment, and those of them that somebody asked for before that. Their values are in the first frame. -/
  loose : ST.Ref σ (Array String)
  early : ST.Ref σ (Array String)
  /-- About how many steps the machine would take (`Costs.lean`): until now, for what is being compiled, and where each event began. -/
  work : ST.Ref σ Nat
  cost : ST.Ref σ Nat
  marks : ST.Ref σ (Array Nat)
  prices : Prices
  /-- What has to be shown, when that is known. A run that shows something else stops at once. -/
  want : Option (Array String)
  /-- The values of the parts that are looked at, by their numbers. -/
  probes : ST.Ref σ (Array Seen)

/-- What a built-in function can use. -/
structure Rt (σ : Type) extends State σ where
  call : Value → Value → Array Value → M σ Value
  construct : Value → Array Value → Value → M σ Value

section
variable {σ : Type}

def unknown {α : Type} (why : String) : M σ α := throw (.unknown why)

namespace Rt
variable (r : Rt σ)

def obj (i : Nat) : M σ Obj := do return (← r.heap.get)[i]!

def alloc (o : Obj) : M σ Value := r.heap.modifyGet fun h => (.obj h.size, h.push o)

def array (es : Array Value) : M σ Value := r.alloc { proto := some Known.arrayProto.at, kind := .array es }

def object (ps : List (String × Value)) : M σ Value :=
  r.alloc { proto := some Known.objectProto.at, props := .ofList (ps.map fun (k, v) => (.str k, { value := v })) }

/-- An error that the standard throws. Its message is another one in each engine, so a script that looks at it isn't known. -/
def fail {α : Type} (kind : Known) : M σ α := do
  throw (.thrown (← r.alloc { proto := some kind.at, kind := .error none }))

def typeError {α : Type} : M σ α := r.fail .typeErrorProto

def burn (n : Nat := 1) : M σ Unit := do
  let left ← r.fuel.get
  if left < n then throw .fuel
  r.fuel.set (left - n)

/-- The machine would take so many steps for this. -/
def spend (n : Nat) : M σ Unit := r.work.modify (· + n)

/-- Going through so many characters or elements costs something when they are many. A proposal can make a text longer and longer, and read all of it in each round. -/
def burnFor (n : Nat) : M σ Unit := if n ≥ 256 then r.burn (n / 32) else return ()

/-- The same for what only copies them. -/
def burnCopy (n : Nat) : M σ Unit := if n ≥ 8192 then r.burn (n / 4096) else return ()

end Rt

/-! ## Numbers and Strings -/

def isWhole (x : Float) : Bool := x == x.floor && x.abs < 1e15

def wholeText (x : Float) : String := toString x.toInt64.toInt

def numberToString (x : Float) : String := if isWhole x then wholeText (if x == 0 then 0 else x) else numberName x

def isAscii (s : String) : Bool := s.utf8ByteSize == s.length

/-- The code units of a String, which has no half of a pair in it. -/
def unitsOf (s : String) : Array Nat := (Source.ofString s).toArray

def sizeOfText (s : String) : Nat := if isAscii s then s.length else s.foldl (fun n c => if c.toNat ≥ 0x10000 then n + 2 else n + 1) 0

/-- The String with these code units. One with half of a pair isn't known here. -/
def ofUnits (us : Array Nat) : M σ String := do
  let us := us.toList
  let rec go : List Nat → String → M σ String
    | [], s => return s
    | a :: b :: rest, s =>
      if 0xD800 ≤ a && a ≤ 0xDBFF && 0xDC00 ≤ b && b ≤ 0xDFFF then go rest (s.push (Char.ofNat (0x10000 + (a - 0xD800) * 0x400 + (b - 0xDC00))))
      else if 0xD800 ≤ a && a ≤ 0xDFFF then unknown "half of a surrogate pair" else go (b :: rest) (s.push (Char.ofNat a))
    | [a], s => if 0xD800 ≤ a && a ≤ 0xDFFF then unknown "half of a surrogate pair" else return s.push (Char.ofNat a)
  go us ""

/-- The part of a String from one code unit to another one. -/
def slice (s : String) (a b : Nat) : M σ String :=
  if a ≥ b then return "" else if isAscii s then return String.Pos.Raw.extract s ⟨a⟩ ⟨min b s.length⟩ else ofUnits ((unitsOf s).extract a b)

/-- The code unit at a place. -/
def unitAt (s : String) (i : Nat) : Option Nat :=
  if isAscii s then (if i < s.length then some (String.Pos.Raw.get s ⟨i⟩).toNat else none) else (unitsOf s)[i]?

def charAt (s : String) (i : Nat) : M σ Value := do
  if isAscii s then return if i < s.length then .str (String.singleton (String.Pos.Raw.get s ⟨i⟩)) else .undef
  match (unitsOf s)[i]? with
  | some u => return .str (← ofUnits #[u])
  | none => return .undef

def isSpace (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13) || c.toNat == 0xA0 || c.toNat == 0xFEFF || c.toNat == 0x1680 || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) ||
  c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x202F || c.toNat == 0x205F || c.toNat == 0x3000

def trimLeft (cs : List Char) : List Char := cs.dropWhile isSpace
def trimRight (cs : List Char) : List Char := (cs.reverse.dropWhile isSpace).reverse

/-- The longest decimal number at the start of a text, and what is behind it. -/
def decimalAt (cs : List Char) : Option (Float × List Char) := do
  let (neg, cs) := match cs with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  let sign (x : Float) : Float := if neg then -x else x
  if "Infinity".toList.isPrefixOf cs then return (sign (1.0 / 0.0), cs.drop 8)
  let whole := cs.takeWhile Char.isDigit
  let rest := cs.drop whole.length
  let (part, rest) := match rest with
    | '.' :: r => let p := r.takeWhile Char.isDigit; if whole.isEmpty && p.isEmpty then ([], rest) else (p, r.drop p.length)
    | _ => ([], rest)
  guard !(whole.isEmpty && part.isEmpty)
  let digits := (whole ++ part).foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  let (e, rest) : Int × List Char := match rest with
    | c :: r =>
      if c == 'e' || c == 'E' then
        let (en, r') := match r with | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
        let ds := r'.takeWhile Char.isDigit
        if ds.isEmpty then (0, rest) else
          let n : Int := (ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0 : Nat)
          (if en then -n else n, r'.drop ds.length)
      else (0, rest)
    | [] => (0, rest)
  return (sign (floatOf digits (e - part.length)), rest)

def digitOf (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c && c ≤ 'z' then c.toNat - 87 else if 'A' ≤ c && c ≤ 'Z' then c.toNat - 55 else 99

/-- StringToNumber. -/
def textToNumber (s : String) : Float :=
  let cs := trimRight (trimLeft s.toList)
  let nan : Float := 0.0 / 0.0
  let inRadix (radix : Nat) (ds : List Char) : Float :=
    if ds.isEmpty || ds.any (fun c => digitOf c ≥ radix) then nan else floatOf (ds.foldl (fun n c => n * radix + digitOf c) 0) 0
  match cs with
  | [] => 0
  | '0' :: c :: ds =>
    if c == 'x' || c == 'X' then inRadix 16 ds else if c == 'o' || c == 'O' then inRadix 8 ds else if c == 'b' || c == 'B' then inRadix 2 ds
    else match decimalAt cs with | some (x, []) => x | _ => nan
  | cs => match decimalAt cs with | some (x, []) => x | _ => nan

/-- A finite Number as `m * 2 ^ e`. -/
def partsOfFloat (x : Float) : Int × Int :=
  let bits : Nat := x.toBits.toNat
  let e : Nat := bits / 2 ^ 52 % 2048
  let m : Nat := bits % 2 ^ 52
  let (m, e) : Nat × Int := if e == 0 then (m, -1074) else (m + 2 ^ 52, (e : Int) - 1075)
  (if bits ≥ 2 ^ 63 then -(m : Int) else m, e)

/-- The whole Number closest to zero that is as far from `x`. -/
def truncate (x : Float) : Float := if x < 0 then -(-x).floor else x.floor

/-- The remainder, which has the sign of the first one. -/
def remainder (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0 then 0.0 / 0.0
  else if y.isInf || x == 0 then x
  else
    let r : Float :=
      if x.abs < 9.2e18 && y.abs < 9.2e18 && x == x.floor && y == y.floor then .ofInt (Int.ofNat (x.abs.toUInt64 % y.abs.toUInt64).toNat)
      else
        let (a, e) := partsOfFloat x.abs
        let (b, f) := partsOfFloat y.abs
        let g := min e f
        let n := (a * 2 ^ (e - g).toNat) % (b * 2 ^ (f - g).toNat)
        (Float.ofInt n).scaleB g
    if x < 0 || (x == 0 && 1.0 / x < 0) then -r else r

def ofInt32 (u : UInt32) : Float := .ofInt u.toInt32.toInt

/-- ToIntegerOrInfinity. -/
def toInteger (x : Float) : Float := if x.isNaN then 0 else truncate x

/-- A whole number from a relative place, in `0 … n`. -/
def relative (x : Float) (n : Nat) : Nat :=
  let x := toInteger x
  if x < 0 then (if x + n.toFloat < 0 then 0 else (x + n.toFloat).toUInt64.toNat) else if x ≥ n.toFloat then n else x.toUInt64.toNat

def power (x y : Float) : Float :=
  if y.isNaN then y else if y == 0 then 1 else if x.abs == 1 && y.isInf then 0.0 / 0.0 else Float.pow x y

/-- The place that a name means in an array. -/
def indexOfName (s : String) : Option Nat :=
  if s.isEmpty || s.length > 10 || !s.all Char.isDigit || (s.length > 1 && s.front == '0') then none
  else let n := s.toNat!; if n < 4294967295 then some n else none

def indexOfNumber (x : Float) : Option Nat := if x ≥ 0 && x < 4294967295 && x == x.floor then some x.toUInt64.toNat else none

def typeName (isCallable : Bool) : Value → String
  | .undef | .none => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .big _ => "bigint"
  | .sym _ => "symbol"
  | .obj _ => if isCallable then "function" else "object"

def truthy : Value → Bool
  | .undef | .null | .none => false
  | .bool b => b
  | .num x => !(x == 0 || x.isNaN)
  | .str s => !s.isEmpty
  | .big n => n != 0
  | .obj _ | .sym _ => true

def strictEq : Value → Value → Bool
  | .undef, .undef | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .big a, .big b => a == b
  | .obj a, .obj b | .sym a, .sym b => a == b
  | _, _ => false

/-! ## Objects -/

namespace Rt
variable (r : Rt σ)

def isCallable (v : Value) : M σ Bool := do
  match v with
  | .obj i => return match (← r.obj i).kind with | .func _ | .native _ | .bound .. | .settler .. => true | _ => false
  | _ => return false

/-- The prototype in which the properties of a value are looked up that is no object. -/
def protoOfPrimitive : Value → Option Known
  | .str _ => some .stringProto
  | .num _ => some .numberProto
  | .bool _ => some .booleanProto
  | .big _ => some .bigintProto
  | .sym _ => some .symbolProto
  | _ => none

/-! ### Typed arrays -/

def ofElement : Element → Value
  | .num x => .num x
  | .big n => .big n

/-- An element of a typed array. -/
def readView (t : ElementType) (buffer start length i : Nat) : M σ (Option Value) := do
  if i ≥ length then return none
  match (← r.obj buffer).kind with
  | .buffer bytes => return some (ofElement (t.read bytes (start + i * t.size)))
  | _ => return none

def writeView (t : ElementType) (buffer start length i : Nat) (e : Element) : M σ Unit := do
  if i < length then r.heap.modify fun h => h.modify buffer fun o => match o with
    | ⟨proto, .buffer bytes, props, level, guard⟩ => ⟨proto, .buffer (t.write bytes (start + i * t.size) e), props, level, guard⟩
    | o => o

/-- The elements of a typed array, if it is one. -/
def viewElements? (v : Value) : M σ (Option (Array Value)) := do
  let .obj i := v | return none
  let .view t b start n := (← r.obj i).kind | return none
  let .buffer bytes := (← r.obj b).kind | return none
  return some ((Array.range n).map fun i => ofElement (t.read bytes (start + i * t.size)))

/-- An own property that isn't in the table. -/
def ownSpecial (i : Nat) (o : Obj) (k : Key) : M σ (Option Property) := do
  match o.kind, k with
  | .array es, .str s =>
    if s == "length" then return some { value := .num es.size.toFloat, enumerable := false, configurable := false }
    match indexOfName s with
    | some n => match es[n]? with
      | some .none | none => return none
      | some v => return some { value := v, writable := o.level < 3, configurable := o.level < 2 }
    | none => return none
  | .view t b start n, .str s => match indexOfName s with
    | some j => return (← r.readView t b start n j).map fun v => { value := v }
    | none => return none
  | .box (.str t), .str s =>
    if s == "length" then return some { value := .num (sizeOfText t).toFloat, writable := false, enumerable := false, configurable := false }
    match indexOfName s with
    | some n => match ← charAt t n with
      | .undef => return none
      | v => return some { value := v, writable := false, configurable := false }
    | none => return none
  | .func f, .str s =>
    if s == "prototype" && f.isConstructor then
      -- It is made when somebody asks for it.
      let p ← r.alloc { proto := some Known.objectProto.at, props := .ofList [(.str "constructor", { value := .obj i, enumerable := false })] }
      let prop : Property := { value := p, enumerable := false, configurable := false }
      r.heap.modify fun h => h.modify i fun o => { o with props := o.props.set k prop }
      return some prop
    if s == "length" then return some { value := .num f.length.toFloat, writable := false, enumerable := false }
    if s == "name" then match f.name with
      | some x => return some { value := .str x, writable := false, enumerable := false }
      | none => unknown "the name of a function"
    if s == "caller" || s == "arguments" then unknown s
    return none
  | .native _, .str s | .bound .., .str s => if s == "name" || s == "length" then unknown s!"the {s} of a function" else return none
  | .error none, .str s => if s == "message" || s == "stack" then unknown "the message of an error" else return none
  | .error _, .str s => if s == "stack" then unknown "the stack of an error" else return none
  -- Also what it inherits isn't known, as its tag.
  | .host n, .str s => unknown s!"{n}.{s}"
  | .host n, .sym _ => unknown s!"what {n} is"
  | _, _ => return none

def getOwn (i : Nat) (k : Key) : M σ (Option Property) := do
  let o ← r.obj i
  match o.props.get? k with
  | some p => return some p
  | none => r.ownSpecial i o k

partial def lookup (i : Nat) (k : Key) : M σ (Option Property) := do
  let guard := (← r.obj i).guard
  if guard.hides k then unknown "what an engine says of an error or a function"
  match ← r.getOwn i k with
  | some p => return some p
  | none =>
    let above ← match (← r.obj i).proto with
      | some j => lookup j k
      | none => pure none
    if above.isNone && guard.isOpen k then unknown "a property that only engines may have"
    return above

/-- A property of the object itself, for a script that asks whether it has one. -/
def askOwn (i : Nat) (k : Key) : M σ (Option Property) := do
  let o ← r.obj i
  let isHidden : Bool := match o.kind, k with
    | .func _, .str s | .native _, .str s | .bound .., .str s => s == "caller" || s == "arguments"
    | _, _ => false
  if isHidden || o.guard.hides k then unknown "what an engine says of an error or a function"
  let own ← r.getOwn i k
  if own.isNone then
    if o.guard.isOpen k then discard (r.lookup i k)
    if let (.error _, .str s) := (o.kind, k) then if namesOfErrors.contains s then unknown "what an engine says of an error"
  return own

/-- What an object inherits by a name, for somebody who sets that. Only names that engines do have stop the machine here. -/
partial def lookupToSet (i : Nat) (k : Key) : M σ (Option Property) := do
  let o ← r.obj i
  let .str s := k | r.lookup i k
  if o.guard == .errors && (s == "stack" || s == "toSource") || o.guard == .functions && (s == "caller" || s == "arguments") then unknown "what an engine says of an error or a function"
  match ← r.getOwn i k with
  | some p => return some p
  | none =>
    let above ← match o.proto with
      | some j => lookupToSet j k
      | none => pure none
    if above.isNone && (o.guard == .shared || o.guard == .prototype) && namesOfEngines.contains s then unknown "a property that engines have"
    return above

def valueOfProperty (this : Value) (p : Property) : M σ Value :=
  match p.value with
  | .none => unknown "something of the standard"
  | v => if p.isAccessor then (if v matches .undef then return .undef else r.call v this #[]) else return v

/-- GetV. -/
def get (v : Value) (k : Key) : M σ Value := do
  match v with
  | .obj i => match ← r.lookup i k with
    | some p => r.valueOfProperty v p
    | none => return .undef
  | .undef | .null | .none => r.typeError
  | .str s =>
    match k with
    | .str "length" => return .num (sizeOfText s).toFloat
    | .str x => match indexOfName x with
      | some n => charAt s n
      | none => method v k
    | _ => method v k
  | _ => method v k
where
  method (v : Value) (k : Key) : M σ Value := do
    match protoOfPrimitive v with
    | some p => match ← r.lookup p.at k with
      | some p => r.valueOfProperty v p
      | none => return .undef
    | none => return .undef

def getName (v : Value) (x : String) : M σ Value := r.get v (.str x)

/-- The elements of an array, if it is one. -/
def elements? (v : Value) : M σ (Option (Array Value)) := do
  match v with
  | .obj i => return match (← r.obj i).kind with | .array es => some es | _ => none
  | _ => return none

def setElements (i : Nat) (es : Array Value) : M σ Unit := r.heap.modify fun h => h.modify i fun o => { o with kind := .array es }

/-- Adds or changes an own property. `false` when the object doesn't let it. -/
def define (i : Nat) (k : Key) (p : Property) : M σ Bool := do
  r.heap.modifyGet fun h =>
    if h' : i < h.size then
      let o := h[i]
      let h := h.set i default
      let isPlain := !p.isAccessor && p.writable && p.enumerable && p.configurable
      let (ok, o) := match o with
        | ⟨proto, .array es, props, level, guard⟩ =>
          match k with
          | .str s =>
            match indexOfName s with
            | some n =>
              if !isPlain || level > 0 then (false, ⟨proto, .array es, props, level, guard⟩)
              else if n < es.size then (true, ⟨proto, .array (es.set! n p.value), props, level, guard⟩)
              else if n == es.size then (true, ⟨proto, .array (es.push p.value), props, level, guard⟩)
              else if n < es.size + 100000 then (true, ⟨proto, .array ((es ++ Array.replicate (n - es.size) Value.none).push p.value), props, level, guard⟩)
              else (false, ⟨proto, .array es, props, level, guard⟩)
            | none => if level > 0 then (false, ⟨proto, .array es, props, level, guard⟩) else (true, ⟨proto, .array es, props.set k p, level, guard⟩)
          | _ => (true, ⟨proto, .array es, props.set k p, level, guard⟩)
        | ⟨proto, kind, props, level, guard⟩ =>
          match props.get? k with
          | some q => if q.configurable || (q.writable && !p.isAccessor) then (true, ⟨proto, kind, props.set k p, level, guard⟩) else (false, ⟨proto, kind, props, level, guard⟩)
          | none => if level > 0 then (false, ⟨proto, kind, props, level, guard⟩) else (true, ⟨proto, kind, props.set k p, level, guard⟩)
      (ok, h.set! i o)
    else (false, h)

/-- Set. A script that isn't strict doesn't notice when it can't be done. `toElement` makes a value one of a typed array. -/
partial def setWith (toElement : ElementType → Value → M σ Element) (v : Value) (k : Key) (x : Value) (strict : Bool) : M σ Unit := do
  match v with
  | .obj i =>
    let o ← r.obj i
    if let .host n := o.kind then
      match o.props.get? k with
      | some p => if p.isAccessor then own i p; return
      | none => pure ()
      unknown s!"{n} is changed"
    if let .array es := o.kind then
      if let .str "length" := k then
        let .num n := x | unknown "the length of an array"
        let some n := indexOfNumber n | r.fail .rangeErrorProto
        if n > 1000000 then unknown "a long array"
        r.burnFor n
        r.setElements i (if n ≤ es.size then es.extract 0 n else es ++ Array.replicate (n - es.size) Value.none)
        return
    if let .view t b start n := o.kind then
      if let .str s := k then
        if let some j := indexOfName s then
          r.writeView t b start n j (← toElement t x)
          return
    match o.props.get? k with
    | some p => own i p
    | none =>
      match ← r.ownSpecial i o k with
      | some p => own i p
      | none =>
        -- A property of a prototype can have a setter, or be read only.
        let inherited ← r.lookupToSet i k
        match inherited with
        | some p =>
          if p.isAccessor then own i p
          else if !p.writable then refused
          else add i
        | none => add i
  | .undef | .null | .none => r.typeError
  | _ => refused
where
  refused : M σ Unit := do if strict then r.typeError
  add (i : Nat) : M σ Unit := do unless ← r.define i k { value := x } do refused
  own (i : Nat) (p : Property) : M σ Unit := do
    if p.isAccessor then match p.setter with
      | .undef => refused
      | f => discard (r.call f v #[x])
    else if !p.writable then refused
    else unless ← r.define i k { p with value := x } do refused


/-- The own keys in the order of the standard: places first, then Strings, then Symbols. -/
def ownKeys (i : Nat) : M σ (Array Key) := do
  let o ← r.obj i
  let special : Array Key := match o.kind with
    | .array es => (es.zipIdx.filterMap fun (v, j) => match v with | .none => none | _ => some (Key.str (toString j)))
    | .box (.str s) => (Array.range (sizeOfText s)).map fun j => .str (toString j)
    | .view _ _ _ n => (Array.range n).map fun j => .str (toString j)
    | _ => #[]
  -- Private names aren't properties for anybody else.
  let keys := (o.props.items.map (·.1)).filter fun | .str s => !s.startsWith "\x00" | _ => true
  let places := (keys.filterMap fun | .str s => (indexOfName s).map fun n => (n, s) | _ => none).qsort fun a b => a.1 < b.1
  let names := keys.filter fun | .str s => (indexOfName s).isNone | _ => false
  let symbols := keys.filter fun | .sym _ => true | _ => false
  match o.kind with
  | .func _ | .native _ | .bound .. => if keys.isEmpty then pure () else pure ()
  | .host n => unknown s!"the properties of {n}"
  | _ => pure ()
  return special ++ places.map (fun p => .str p.2) ++ names ++ symbols

/-- Engines may list more of a constructor, and less of an error. -/
def mustBeListed (o : Obj) : M σ Unit := do
  if o.guard == .shared then unknown "the properties of a built-in object"
  if let .error _ := o.kind then
    if o.props.items.any fun (k, p) => p.enumerable && (match k with | .str s => namesOfErrors.contains s | _ => false) then unknown "the properties of an error"

/-- The names of the own properties that are listed. -/
def enumerableNames (v : Value) : M σ (Array String) := do
  match v with
  | .obj i =>
    let keys ← r.ownKeys i
    let o ← r.obj i
    mustBeListed o
    return keys.filterMap fun
      | .str s => match o.props.get? (.str s) with
        | some p => if p.enumerable then some s else none
        | none => some s
      | _ => none
  | .str s => return (Array.range (sizeOfText s)).map toString
  | .undef | .null | .none => r.typeError
  | _ => return #[]

/-! ## Conversions -/

inductive Hint where
  | any | string | number
deriving BEq

def toPrimitive (v : Value) (hint : Hint := .any) : M σ Value := do
  match v with
  | .obj _ =>
    match ← r.get v (.sym 3) with
    | .undef | .null =>
      let order := if hint == .string then ["toString", "valueOf"] else ["valueOf", "toString"]
      for m in order do
        let f ← r.getName v m
        if ← r.isCallable f then
          match ← r.call f v #[] with
          | .obj _ => pure ()
          | w => return w
      r.typeError
    | f =>
      match ← r.call f v #[.str (match hint with | .any => "default" | .string => "string" | .number => "number")] with
      | .obj _ => r.typeError
      | w => return w
  | _ => return v

def toNumeric (v : Value) : M σ Value := do
  match v with
  | .num _ | .big _ => return v
  | .undef | .none => return .num (0.0 / 0.0)
  | .null => return .num 0
  | .bool b => return .num (if b then 1 else 0)
  | .str s => r.burnFor s.utf8ByteSize; return .num (textToNumber s)
  | .sym _ => r.typeError
  | .obj _ => match ← r.toPrimitive v .number with
    | .num x => return .num x
    | .big n => return .big n
    | .undef | .none => return .num (0.0 / 0.0)
    | .null => return .num 0
    | .bool b => return .num (if b then 1 else 0)
    | .str s => return .num (textToNumber s)
    | _ => r.typeError

def toNumber (v : Value) : M σ Float := do
  match v with
  | .num x => return x
  | _ => match ← r.toNumeric v with
    | .num x => return x
    | _ => r.typeError

/-- ToBigInt, as far as it is needed here. -/
def toBig (v : Value) : M σ Int := do
  match ← r.toPrimitive v .number with
  | .big n => return n
  | .bool b => return if b then 1 else 0
  | .str _ => unknown "a String as a BigInt"
  | _ => r.typeError

/-- A value as an element of a typed array. -/
def toElement (t : ElementType) (v : Value) : M σ Element := do
  if t.isBig then return .big (← r.toBig v) else return .num (← r.toNumber v)

def set (v : Value) (k : Key) (x : Value) (strict : Bool) : M σ Unit := r.setWith r.toElement v k x strict

def setName (v : Value) (x : String) (w : Value) : M σ Unit := r.set v (.str x) w true

def toStr (v : Value) : M σ String := do
  match v with
  | .str s => return s
  | .num x => return numberToString x
  | .bool b => return if b then "true" else "false"
  | .undef | .none => return "undefined"
  | .null => return "null"
  | .big n => return toString n
  | .sym _ => r.typeError
  | .obj _ => match ← r.toPrimitive v .string with
    | .str s => return s
    | .num x => return numberToString x
    | .bool b => return if b then "true" else "false"
    | .undef | .none => return "undefined"
    | .null => return "null"
    | .big n => return toString n
    | _ => r.typeError

def toKey (v : Value) : M σ Key := do
  match v with
  | .str s => return .str s
  | .sym i => return .sym i
  | .num x => return .str (numberToString x)
  | _ => match ← r.toPrimitive v .string with
    | .sym i => return .sym i
    | w => return .str (← r.toStr w)

partial def looseEq (a b : Value) : M σ Bool := do
  match a, b with
  | .undef, .null | .null, .undef | .undef, .undef | .null, .null => return true
  | .undef, _ | .null, _ | _, .undef | _, .null => return false
  | .num x, .str s | .str s, .num x => r.burnFor s.utf8ByteSize; return x == textToNumber s
  | .bool x, _ => looseEq (.num (if x then 1 else 0)) b
  | _, .bool x => looseEq a (.num (if x then 1 else 0))
  | .obj i, .obj j => return i == j
  | .obj _, _ => looseEq (← r.toPrimitive a) b
  | _, .obj _ => looseEq a (← r.toPrimitive b)
  | .big n, .num x | .num x, .big n => return Float.ofInt n == x
  | .big n, .str s | .str s, .big n => return Float.ofInt n == textToNumber s
  | _, _ => return strictEq a b

/-- Whether the first is less: `none` when one of them is NaN. -/
def less (a b : Value) : M σ (Option Bool) := do
  match a, b with
  | .num x, .num y => return if x.isNaN || y.isNaN then none else some (x < y)
  | _, _ =>
    let a ← r.toPrimitive a .number
    let b ← r.toPrimitive b .number
    match a, b with
    | .str s, .str t => return some (lessText s t)
    | _, _ => match ← r.toNumeric a, ← r.toNumeric b with
      | .num x, .num y => return if x.isNaN || y.isNaN then none else some (x < y)
      | .big x, .big y => return some (x < y)
      | .big x, .num y => return if y.isNaN then none else some (Float.ofInt x < y)
      | .num x, .big y => return if x.isNaN then none else some (x < Float.ofInt y)
      | _, _ => r.typeError
where
  /-- By code units. -/
  lessText (s t : String) : Bool := if isAscii s && isAscii t then s < t else lessUnits (Source.ofString s) (Source.ofString t)
  lessUnits : List Nat → List Nat → Bool
    | _, [] => false
    | [], _ => true
    | a :: as, b :: bs => a < b || (a == b && lessUnits as bs)

def add (a b : Value) : M σ Value := do
  match a, b with
  | .num x, .num y => return .num (x + y)
  | .str s, .str t => r.burnCopy (s.utf8ByteSize + t.utf8ByteSize); return .str (s ++ t)
  | .str s, .num y => r.burnCopy s.utf8ByteSize; return .str (s ++ numberToString y)
  | _, _ =>
    let a ← r.toPrimitive a
    let b ← r.toPrimitive b
    match a, b with
    | .str s, _ => r.burnCopy s.utf8ByteSize; return .str (s ++ (← r.toStr b))
    | _, .str t => r.burnCopy t.utf8ByteSize; return .str ((← r.toStr a) ++ t)
    | _, _ => match ← r.toNumeric a, ← r.toNumeric b with
      | .num x, .num y => return .num (x + y)
      | .big x, .big y => return .big (x + y)
      | _, _ => r.typeError

/-- An operation on two Numbers. Those on BigInts are few here. -/
def arith (op : BinaryOp) (a b : Value) : M σ Value := do
  match ← r.toNumeric a, ← r.toNumeric b with
  | .num x, .num y =>
    return .num <| match op with
      | .sub => x - y
      | .mul => x * y
      | .div => x / y
      | .rem => remainder x y
      | .exp => power x y
      | .bitAnd => ofInt32 (toUint32 x &&& toUint32 y)
      | .bitOr => ofInt32 (toUint32 x ||| toUint32 y)
      | .bitXor => ofInt32 (toUint32 x ^^^ toUint32 y)
      | .shl => ofInt32 (toUint32 x <<< (toUint32 y % 32))
      | .sar => .ofInt ((toUint32 x).toInt32 >>> (toUint32 y % 32).toInt32).toInt
      | .shr => .ofInt (toUint32 x >>> (toUint32 y % 32)).toNat
      | _ => x + y
  | .big x, .big y =>
    match op with
    | .sub => return .big (x - y)
    | .mul => return .big (x * y)
    | .div => if y == 0 then r.fail .rangeErrorProto else return .big (x.tdiv y)
    | .rem => if y == 0 then r.fail .rangeErrorProto else return .big (x.tmod y)
    | .exp => if y < 0 then r.fail .rangeErrorProto else if y > 10000 then unknown "a large BigInt" else return .big (x ^ y.toNat)
    | _ => unknown "an operation on BigInts"
  | _, _ => r.typeError

partial def instanceOf (v f : Value) : M σ Bool := do
  unless ← r.isCallable f do r.typeError
  match v, f with
  | .obj i, .obj j =>
    if let .bound g _ _ := (← r.obj j).kind then return ← instanceOf v g
    let .obj p ← r.getName f "prototype" | r.typeError
    go p (← r.obj i).proto
  | _, _ => return false
where
  go (p : Nat) : Option Nat → M σ Bool
    | none => return false
    | some i => do if i == p then return true else go p (← r.obj i).proto

/-! ## Iterators -/

/-- One more value of a built-in iterator. -/
def advance (i : Nat) : M σ (Option Value) := do
  let o ← r.obj i
  let .iter s n := o.kind | unknown "an iterator"
  let step (v : Option Value) (next : Nat) : M σ (Option Value) := do
    r.heap.modify fun h => h.modify i fun o => { o with kind := .iter (if v.isNone then .list #[] else s) next }
    return v
  let pair (a b : Value) : M σ Value := r.array #[a, b]
  let entry (o : Nat) : M σ (Option (Value × Value × Nat)) := do
    let items := match (← r.obj o).kind with | .map m | .set m => m.items | _ => #[]
    let mut j := n
    while j < items.size do
      match items[j]! with
      | (.none, _) => j := j + 1
      | (k, v) => return some (k, v, j + 1)
    return none
  let value (v : Value) : Value := match v with | .none => .undef | v => v
  match s with
  | .values o | .keys o | .entries o =>
    let some es ← (do match ← r.elements? (.obj o) with | some es => pure (some es) | none => r.viewElements? (.obj o)) | unknown "an iterator of something else"
    if h : n < es.size then
      match s with
      | .values _ => step (some (value es[n])) (n + 1)
      | .keys _ => step (some (.num n.toFloat)) (n + 1)
      | _ => step (some (← pair (.num n.toFloat) (value es[n]))) (n + 1)
    else step none n
  | .text t =>
    let some c := t.toList[n]? | step none n
    step (some (.str (String.singleton c))) (n + 1)
  | .mapValues o => match ← entry o with
    | some (_, v, j) => step (some v) j
    | none => step none n
  | .mapKeys o => match ← entry o with
    | some (k, _, j) => step (some k) j
    | none => step none n
  | .mapEntries o => match ← entry o with
    | some (k, v, j) => step (some (← pair k v)) j
    | none => step none n
  | .list vs => if h : n < vs.size then step (some vs[n]) (n + 1) else step none n

def iterator (s : Source) : M σ Value := r.alloc { proto := some Known.arrayIteratorProto.at, kind := .iter s 0 }

/-- Goes on with a generator. `none`: it is at its end, with that value. -/
def resume (g : Nat) (how : Resume) : M σ Pause := do
  match (← r.generators.get)[g]? with
  | none => return .finished .undef
  | some (.running, _) => r.typeError
  | some (.finished, _) => match how with
    | .next _ => return .finished .undef
    | .throw_ v => throw (.thrown v)
    | .return_ v => return .finished v
  | some (.waiting, go) =>
    r.burn
    r.generators.modify (·.set! g (.running, fun _ => return .finished .undef))
    let depth ← r.depth.get
    let p ← tryCatch (go how) fun e => do
      r.generators.modify (·.set! g (.finished, fun _ => return .finished .undef))
      throw e
    r.depth.set depth
    match p with
    | .yielded _ => r.generators.modify (·.modify g fun (_, go) => (.waiting, go))
    | .finished _ => r.generators.modify (·.set! g (.finished, fun _ => return .finished .undef))
    return p

/-- What an iterator is: a built-in one, a generator, or an object with `next`. -/
inductive Iterator where
  | builtin (i : Nat)
  | generator (g : Nat)
  | other (o next : Value)

def iteratorOf (v : Value) : M σ Iterator := do
  let m ← r.get v (.sym 0)
  unless ← r.isCallable m do r.typeError
  let it ← r.call m v #[]
  match it with
  | .obj i => match (← r.obj i).kind with
    | .iter .. => return .builtin i
    | .generator g => return .generator g
    | _ => return .other it (← r.getName it "next")
  | _ => r.typeError

/-- Tells an iterator that nobody asks for more. -/
def close : Iterator → M σ Unit
  | .builtin _ => return ()
  | .generator g => discard (r.resume g (.return_ .undef))
  | .other o _ => do
    let f ← r.getName o "return"
    match f with
    | .undef | .null => return ()
    | f => discard (r.call f o #[])

def nextOf : Iterator → M σ (Option Value)
  | .builtin i => r.advance i
  | .generator g => do match ← r.resume g (.next .undef) with | .yielded v => return some v | .finished _ => return none
  | .other o next => do
    let x ← r.call next o #[]
    let .obj _ := x | r.typeError
    if truthy (← r.getName x "done") then return none else return some (← r.getName x "value")

/-- All values of something that can be gone through. -/
partial def listOf (v : Value) : M σ (Array Value) := do
  match ← r.elements? v with
  | some es => r.burnFor es.size; r.spend (300 + 500 * es.size); return es.map fun | .none => .undef | v => v
  | none =>
    if let .str s := v then r.burnFor s.utf8ByteSize; return s.toList.toArray.map fun c => .str (String.singleton c)
    let it ← r.iteratorOf v
    let mut out := #[]
    repeat
      r.burn
      match ← r.nextOf it with
      | some x => out := out.push x
      | none => break
    return out

def append (s : String) : M σ Unit := do
  if let some want := r.want then
    unless want[(← r.out.get).size]? == some s do unknown "another output"
  r.out.modify (·.push s)

end Rt

end

end Minify.Search.Quick
