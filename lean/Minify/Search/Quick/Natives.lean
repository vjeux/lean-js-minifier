import Minify.Search.Quick.Values

/-!
# A quick evaluator: built-in functions

Those that programs use most, by their names (spec 040 FR4). What isn't here stops the run.
-/

namespace Minify.Search.Quick

abbrev Body := (σ : Type) → Rt σ → (this : Value) → (args : Array Value) → M σ Value

/-- A built-in function: where it is, how many parameters it says it has, and what it does. -/
structure Native where
  name : String
  run : Body
  /-- What `new` does, when it can be called with that. -/
  make : Option Body := none

instance : Inhabited Native := ⟨⟨"", fun _ _ _ _ => throw (.unknown ""), none⟩⟩

section
variable {σ : Type}

def arg (args : Array Value) (i : Nat) : Value := args.getD i .undef

def isUndef : Value → Bool
  | .undef | .none => true
  | _ => false

/-- An element as it is read: a hole is undefined. -/
def readAt (es : Array Value) (i : Nat) : Value := match es[i]? with | some .none | none => .undef | some v => v

def isNullish : Value → Bool
  | .undef | .none | .null => true
  | _ => false

namespace Rt
variable (r : Rt σ)

/-- The elements of `this`, which has to be an array here. -/
def own (this : Value) : M σ (Nat × Array Value) := do
  match this with
  | .obj i => match (← r.obj i).kind with
    | .array es => return (i, es)
    | _ => unknown "an array method on something else"
  | .undef | .null => r.typeError
  | _ => unknown "an array method on something else"

/-- The same for a method that only reads. What is no array, but has a length, is copied into one. -/
def seen (this : Value) : M σ (Nat × Array Value) := do
  match this with
  | .undef | .null | .none => r.typeError
  | _ =>
    if let .obj i := this then
      if let .array es := (← r.obj i).kind then return (i, es)
    let n := toInteger (← r.toNumber (← r.getName this "length"))
    if n > 100000 then unknown "a long array"
    let es ← (Array.range (if n < 0 then 0 else n.toUInt64.toNat)).mapM fun i => r.getName this (toString i)
    match ← r.array es with
    | .obj i => return (i, es)
    | _ => return (0, es)

/-- Elements that are read: holes are undefined. -/
def filled (es : Array Value) : Array Value := if es.any (· matches .none) then es.map fun | .none => .undef | v => v else es

def callback (f : Value) : M σ Unit := do unless ← r.isCallable f do r.typeError

def num (v : Value) : M σ Float := r.toNumber v

/-- A relative place among `n`, or something else when nothing is said. -/
def place (v : Value) (n other : Nat) : M σ Nat := do if isUndef v then return other else return relative (← r.toNumber v) n

/-- Merge sort, with a comparison that is a function of the script. -/
partial def sorted (le : Value → Value → M σ Bool) (vs : Array Value) : M σ (Array Value) := do
  if vs.size ≤ 1 then return vs
  let m := vs.size / 2
  let a ← sorted le (vs.extract 0 m)
  let b ← sorted le (vs.extract m vs.size)
  let mut out := Array.mkEmpty vs.size
  let mut i := 0
  let mut j := 0
  while i < a.size && j < b.size do
    r.burn
    if ← le a[i]! b[j]! then
      out := out.push a[i]!
      i := i + 1
    else
      out := out.push b[j]!
      j := j + 1
  return out ++ a.extract i a.size ++ b.extract j b.size

/-- Engines sort in different ways, and only with an order do they all come to the same. So a function that is none isn't known. -/
def checkOrder (f : Value) (vs : Array Value) : M σ Unit := do
  let sign (a b : Value) : M σ Int := do
    let x ← r.toNumber (← r.call f .undef #[a, b])
    return if x > 0 then 1 else if x < 0 then -1 else 0
  let n := vs.size
  let step := if n ≤ 24 then 1 else n / 16
  for i in [0:n] do
    for j in ([i + 1] ++ ((List.range n).filter fun j => j > i + 1 && j % step == 0)) do
      if j < n then
        let a ← sign vs[i]! vs[j]!
        let b ← sign vs[j]! vs[i]!
        if a > 0 || a + b != 0 then unknown "a comparison that gives no order"

def sortedBy (f : Value) (es : Array Value) : M σ (Array Value) := do
  let holes := es.filter (· matches .none)
  let undefs := es.filter (· matches .undef)
  let vs := es.filter fun | .none | .undef => false | _ => true
  let vs ← if isUndef f then do
      let keyed ← vs.mapM fun v => return (v, ← r.toStr v)
      pure ((keyed.toList.mergeSort fun a b => !(b.2 < a.2)).toArray.map (·.1))
    else do
      let vs ← r.sorted (fun a b => do return !((← r.toNumber (← r.call f .undef #[a, b])) > 0)) vs
      r.checkOrder f vs
      pure vs
  return vs ++ undefs ++ holes

partial def flatten (es : Array Value) (depth : Float) : M σ (Array Value) := do
  let mut out := #[]
  for e in es do
    if let .none := e then continue
    if depth ≥ 1 then
      if let some xs ← r.elements? e then
        out := out ++ (← flatten xs (depth - 1))
        continue
    out := out.push e
  return out

def sameZero (a b : Value) : Bool := sameOf a == sameOf b

def isArray (v : Value) : M σ Bool := return (← r.elements? v).isSome

def indexText (s t : String) (start : Nat) : Option Nat := Id.run do
  let us := unitsOf s
  let vs := unitsOf t
  if vs.size + start > us.size then return none
  for i in [start:us.size + 1 - vs.size] do
    let mut ok := true
    for j in [0:vs.size] do
      if us[i + j]! != vs[j]! then ok := false; break
    if ok then return some i
  return none

def lastIndexText (s t : String) (start : Nat) : Option Nat := Id.run do
  let us := unitsOf s
  let vs := unitsOf t
  if vs.size > us.size then return none
  for k in [0:min start (us.size - vs.size) + 1] do
    let i := min start (us.size - vs.size) - k
    if us.extract i (i + vs.size) == vs then return some i
  return none

/-- The String that a method is called on. -/
def text (this : Value) : M σ String := do
  match this with
  | .undef | .null | .none => r.typeError
  | .str s => return s
  | v => r.toStr v

/-- A pattern that is a String. Regular expressions aren't known here. -/
def pattern (v : Value) : M σ String := do
  match v with
  | .obj i => match (← r.obj i).kind with
    | .box (.str s) => return s
    | _ => if truthy (← r.get v (.str "flags")) then unknown "a regular expression" else r.toStr v
  | v => r.toStr v

def repeated (s : String) (n : Nat) : String := String.join (List.replicate n s)

def padded (this : Value) (args : Array Value) (atStart : Bool) : M σ Value := do
  let s ← r.text this
  let n := toInteger (← r.num (arg args 0))
  let fill ← if isUndef (arg args 1) then pure " " else r.toStr (arg args 1)
  let size := sizeOfText s
  if n ≤ size.toFloat || fill.isEmpty then return .str s
  if n > 1e6 then unknown "a long String"
  let missing := n.toUInt64.toNat - size
  let f := repeated fill (missing / sizeOfText fill + 1)
  let f ← slice f 0 missing
  return .str (if atStart then f ++ s else s ++ f)

/-- The texts around each place where `t` stands. -/
def splitText (s t : String) : M σ (List String) := do
  if t.isEmpty then return s.toList.map String.singleton
  return s.splitOn t

/-- What a replacement says for one match. -/
def expand (s t : String) (at_ : Nat) (by_ : String) : M σ String := do
  if !by_.toList.contains '$' then return by_
  let rec go : List Char → String → M σ String
    | '$' :: '$' :: cs, out => go cs (out.push '$')
    | '$' :: '&' :: cs, out => go cs (out ++ t)
    | '$' :: '`' :: cs, out => do go cs (out ++ (← slice s 0 at_))
    | '$' :: '\'' :: cs, out => do go cs (out ++ (← slice s (at_ + sizeOfText t) (sizeOfText s)))
    | c :: cs, out => go cs (out.push c)
    | [], out => return out
  go by_.toList ""

def replaced (this : Value) (args : Array Value) (all : Bool) : M σ Value := do
  let s ← r.text this
  let t ← r.pattern (arg args 0)
  let by_ := arg args 1
  let isFunction ← r.isCallable by_
  let byText ← if isFunction then pure "" else r.toStr by_
  let mut out := ""
  let mut i := 0
  let n := sizeOfText s
  let k := sizeOfText t
  let mut first := true
  while first || (all && i ≤ n) do
    first := false
    match indexText s t i with
    | none => break
    | some j =>
      let w ← if isFunction then r.toStr (← r.call by_ .undef #[.str t, .num j.toFloat, .str s]) else expand s t j byText
      out := out ++ (← slice s i j) ++ w
      if k == 0 then
        out := out ++ (← slice s j (j + 1))
        i := j + 1
        if j ≥ n then break
      else i := j + k
  return .str (out ++ (← slice s i n))

/-- A number with `f` digits behind the point. -/
def fixed (x : Float) (f : Nat) : String :=
  let neg := x < 0
  let (m, e) := partsOfFloat x.abs
  let m := m.toNat * 10 ^ f
  let n := if e ≥ 0 then m * 2 ^ e.toNat else (2 * m + 2 ^ (-e).toNat) / (2 * 2 ^ (-e).toNat)
  let ds := toString n
  let ds := if ds.length ≤ f then repeated "0" (f + 1 - ds.length) ++ ds else ds
  (if neg && n != 0 then "-" else if neg then "-" else "") ++ (ds.take (ds.length - f)).toString ++ (if f == 0 then "" else "." ++ (ds.drop (ds.length - f)).toString)

def digitsOf (n : Nat) (radix : Nat) : String := .ofList (Nat.toDigits radix n)

def inRadix (x : Float) (radix : Nat) : M σ String := do
  if radix == 10 then return numberToString x
  if x.isNaN then return "NaN"
  if x != x.floor || x.abs ≥ 9e15 then unknown "digits of a fraction"
  let s := digitsOf x.abs.toUInt64.toNat radix
  return if x < 0 then "-" ++ s else s

/-- The value behind a wrapper, or a primitive of the right kind. -/
def unboxed (v : Value) : M σ Value := do
  match v with
  | .obj i => match (← r.obj i).kind with
    | .box w => return w
    | _ => r.typeError
  | v => return v

def entriesOf (v : Value) : M σ (Nat × Entries) := do
  let .obj i := v | r.typeError
  match (← r.obj i).kind with
  | .map m | .set m | .weak m => return (i, m)
  | _ => r.typeError

def withEntries (k : Kind) (m : Entries) : Kind := match k with | .map _ => .map m | .set _ => .set m | .weak _ => .weak m | k => k

/-- Changes the entries of a Map or a Set in place. -/
def changeEntries (i : Nat) (f : Entries → Entries) : M σ Unit := r.heap.modify fun h => h.modify i fun o =>
  match o with
  | ⟨p, .map m, ps, l⟩ => ⟨p, .map (f m), ps, l⟩
  | ⟨p, .set m, ps, l⟩ => ⟨p, .set (f m), ps, l⟩
  | ⟨p, .weak m, ps, l⟩ => ⟨p, .weak (f m), ps, l⟩
  | o => o

def put (m : Entries) (k v : Value) : Entries :=
  let k := match k with | .num x => .num (if x == 0 then 0 else x) | k => k
  match m with
  | ⟨items, index⟩ => match index[sameOf k]? with
    | some i => ⟨items.set! i (k, v), index⟩
    | none => let n := items.size; ⟨items.push (k, v), index.insert (sameOf k) n⟩

def removed (m : Entries) (k : Value) : Entries :=
  match m.index[sameOf k]? with
  | some i => ⟨m.items.set! i (.none, .undef), m.index.erase (sameOf k)⟩
  | none => m

def forEntries (this f self : Value) : M σ Value := do
  r.callback f
  let (i, _) ← r.entriesOf this
  let mut j := 0
  repeat
    let (_, m) ← r.entriesOf (.obj i)
    if h : j < m.items.size then
      match m.items[j] with
      | (.none, _) => pure ()
      | (k, v) => discard (r.call f self #[v, k, this])
      j := j + 1
    else break
  return .undef

/-- Object.prototype.toString. -/
def tagOf (v : Value) : M σ String := do
  match v with
  | .undef | .none => return "[object Undefined]"
  | .null => return "[object Null]"
  | _ =>
    match ← r.get v (.sym 4) with
    | .str s => return s!"[object {s}]"
    | _ => match v with
      | .obj i => return match (← r.obj i).kind with
        | .array _ => "[object Array]"
        | .func _ | .native _ | .bound .. => "[object Function]"
        | .error _ => "[object Error]"
        | .box (.str _) => "[object String]"
        | .box (.num _) => "[object Number]"
        | .box (.bool _) => "[object Boolean]"
        | _ => "[object Object]"
      | .str _ => return "[object String]"
      | .num _ => return "[object Number]"
      | .bool _ => return "[object Boolean]"
      | _ => unknown "the tag of a value"

/-- An object for a value. -/
def toObject (v : Value) : M σ Value := do
  match v with
  | .undef | .null | .none => r.typeError
  | .obj _ => return v
  | v => match protoOfPrimitive v with
    | some p => r.alloc { proto := some p.at, kind := .box v }
    | none => r.typeError

def makeError (k : Known) (args : Array Value) : M σ Value := do
  let message := arg args 0
  let props : Table ← if isUndef message then pure {} else pure (.ofList [(.str "message", { value := .str (← r.toStr message), enumerable := false })])
  let props ← match arg args 1 with
    | .obj _ => match ← getOwnOf r (arg args 1) "cause" with
      | some v => pure (props.set (.str "cause") { value := v, enumerable := false })
      | none => pure props
    | _ => pure props
  r.alloc { proto := some k.at, kind := .error true, props }
where
  getOwnOf (r : Rt σ) (v : Value) (x : String) : M σ (Option Value) := do
    match v with
    | .obj i => match ← r.lookup i (.str x) with
      | some p => return some (← r.valueOfProperty v p)
      | none => return none
    | _ => return none

def descriptorOf (v : Value) (old : Option Property) : M σ Property := do
  let .obj i := v | r.typeError
  let field (x : String) : M σ (Option Value) := do
    match ← r.lookup i (.str x) with
    | some p => return some (← r.valueOfProperty v p)
    | none => return none
  let old := old.getD { writable := false, enumerable := false, configurable := false }
  let flag (x : String) (d : Bool) : M σ Bool := do match ← field x with | some v => return truthy v | none => return d
  let g ← field "get"
  let s ← field "set"
  let enumerable ← flag "enumerable" old.enumerable
  let configurable ← flag "configurable" old.configurable
  if g.isSome || s.isSome then
    return { value := g.getD (if old.isAccessor then old.value else .undef), setter := s.getD (if old.isAccessor then old.setter else .undef), isAccessor := true, enumerable, configurable }
  return { value := (← field "value").getD old.value, writable := ← flag "writable" old.writable, enumerable, configurable }

/-! ### Promises -/

def addJob (act : M σ Unit) : M σ Unit := r.jobs.modify (·.push act)

def newPromise (s : PromiseState σ := {}) : M σ (Nat × Value) := do
  let id ← r.promises.modifyGet fun ps => (ps.size, ps.push s)
  return (id, ← r.alloc { proto := some Known.promiseProto.at, kind := .promise id })

/-- A promise gets its value, and those who wait for it are told. -/
def settle (id : Nat) (status : Status) (v : Value) : M σ Unit := do
  let p := (← r.promises.get)[id]!
  unless p.status == .pending do return
  r.promises.modify fun ps => ps.modify id fun p => { p with status, value := v, isDecided := true, waiting := #[] }
  for (ok, bad) in p.waiting do r.addJob (if status == .fulfilled then ok v else bad v)

/-- PerformPromiseThen, with functions of the evaluator. -/
def subscribe (id : Nat) (ok bad : Value → M σ Unit) : M σ Unit := do
  let p := (← r.promises.get)[id]!
  r.promises.modify fun ps => ps.modify id fun p => { p with isHandled := true }
  match p.status with
  | .pending => r.promises.modify fun ps => ps.modify id fun p => { p with waiting := p.waiting.push (ok, bad) }
  | .fulfilled => r.addJob (ok p.value)
  | .rejected => r.addJob (bad p.value)

def promise? (v : Value) : M σ (Option Nat) := do
  match v with
  | .obj i => return match (← r.obj i).kind with | .promise id => some id | _ => none
  | _ => return none

/-- What a promise resolve function does. -/
def resolveWith (id : Nat) (v : Value) : M σ Unit := do
  match v with
  | .obj _ =>
    let f ← tryCatch (Except.ok <$> r.getName v "then") fun
      | .thrown e => return .error e
      | e => throw e
    match f with
    | .error e => r.settle id .rejected e
    | .ok f =>
      if ← r.isCallable f then
        r.addJob do
          match ← r.promise? v with
          | some other => r.subscribe other (r.settle id .fulfilled) (r.settle id .rejected)
          | none =>
            let ok ← r.alloc { proto := some Known.functionProto.at, kind := .settler id true }
            let bad ← r.alloc { proto := some Known.functionProto.at, kind := .settler id false }
            r.promises.modify fun ps => ps.modify id fun p => { p with isDecided := false }
            tryCatch (discard (r.call f v #[ok, bad])) fun
              | .thrown e => do unless (← r.promises.get)[id]!.isDecided do r.settle id .rejected e
              | e => throw e
      else r.settle id .fulfilled v
  | v => r.settle id .fulfilled v

/-- PromiseResolve: a promise for a value. -/
def promiseFor (v : Value) : M σ (Nat × Value) := do
  match ← r.promise? v with
  | some id => return (id, v)
  | none =>
    let (id, p) ← r.newPromise
    r.resolveWith id v
    return (id, p)

/-- Does something that may throw, and says so to a promise. -/
def orReject (id : Nat) (act : M σ Unit) : M σ Unit := tryCatch act fun
  | .thrown e => r.settle id .rejected e
  | e => throw e

/-- `p.then(ok, bad)`. -/
def thenOf (id : Nat) (ok bad : Value) : M σ Value := do
  let (new, p) ← r.newPromise
  let handler (f : Value) (otherwise : Value → M σ Unit) : M σ (Value → M σ Unit) := do
    if ← r.isCallable f then return fun v => r.orReject new do r.resolveWith new (← r.call f .undef #[v]) else return otherwise
  r.subscribe id (← handler ok (r.settle new .fulfilled)) (← handler bad (r.settle new .rejected))
  return p

/-- `Promise.all`, `allSettled`, `any` and `race`, by their numbers from 0. -/
def gather (args : Array Value) (kind : Nat) : M σ Value := do
  let (id, p) ← r.newPromise
  r.orReject id do
    let vs ← r.listOf (arg args 0)
    let results ← r.array (Array.replicate vs.size .undef)
    let .obj list := results | return ()
    let left ← r.array #[.num vs.size.toFloat]
    let .obj count := left | return ()
    let put (i : Nat) (v : Value) : M σ Unit := do
      discard (r.define list (.str (toString i)) { value := v })
      let n ← r.toNumber (← r.getName (.obj count) "0")
      discard (r.define count (.str "0") { value := .num (n - 1) })
      if n == 1 then
        if kind == 2 then unknown "an AggregateError" else r.resolveWith id results
    if vs.isEmpty then
      if kind == 0 || kind == 1 then r.resolveWith id results else if kind == 2 then unknown "an AggregateError"
    for (v, i) in vs.zipIdx do
      let (q, _) ← r.promiseFor v
      match kind with
      | 0 => r.subscribe q (put i) (r.settle id .rejected)
      | 1 => r.subscribe q (fun v => do put i (← r.object [("status", .str "fulfilled"), ("value", v)])) (fun v => do put i (← r.object [("status", .str "rejected"), ("reason", v)]))
      | 2 => r.subscribe q (r.resolveWith id) (put i)
      | _ => r.subscribe q (r.resolveWith id) (r.settle id .rejected)
  return p

/-! ### JSON -/

def quoted (s : String) : String := s.foldl (init := "\"") (fun out c =>
  if c == '"' then out ++ "\\\"" else if c == '\\' then out ++ "\\\\" else if c == '\n' then out ++ "\\n" else if c == '\r' then out ++ "\\r" else if c == '\t' then out ++ "\\t"
  else if c.toNat == 8 then out ++ "\\b" else if c.toNat == 12 then out ++ "\\f"
  else if c.toNat < 32 then out ++ "\\u" ++ (let d := digitsOf c.toNat 16; repeated "0" (4 - d.length) ++ d) else out.push c) ++ "\""

/-- SerializeJSONProperty. `none`: the value is left out. -/
partial def json (replacer : Value) (only : Option (Array String)) (gap indent : String) (holder : Value) (key : String) (v : Value) (path : List Nat) : M σ (Option String) := do
  r.burn
  let v ← match v with
    | .obj _ | .big _ => do
      let f ← r.getName v "toJSON"
      if ← r.isCallable f then r.call f v #[.str key] else pure v
    | v => pure v
  let v ← if ← r.isCallable replacer then r.call replacer holder #[.str key, v] else pure v
  let v ← match v with
    | .obj i => match (← r.obj i).kind with
      | .box (.num _) => do pure (.num (← r.toNumber v))
      | .box (.str _) => do pure (.str (← r.toStr v))
      | .box w => pure w
      | _ => pure v
    | v => pure v
  match v with
  | .undef | .none | .sym _ => return none
  | .null => return some "null"
  | .bool b => return some (if b then "true" else "false")
  | .num x => return some (if x.isFinite then numberToString x else "null")
  | .str s => return some (quoted s)
  | .big _ => r.typeError
  | .obj i =>
    if ← r.isCallable v then return none
    if path.contains i then r.typeError
    let inner := indent ++ gap
    let wrap (a b : String) (items : Array String) : String :=
      if items.isEmpty then a ++ b
      else if gap.isEmpty then a ++ ",".intercalate items.toList ++ b
      else a ++ "\n" ++ inner ++ (",\n" ++ inner).intercalate items.toList ++ "\n" ++ indent ++ b
    match ← r.elements? v with
    | some es =>
      let mut items := #[]
      for (e, j) in es.zipIdx do
        items := items.push ((← json replacer only gap inner v (toString j) (match e with | .none => .undef | e => e) (i :: path)).getD "null")
      return some (wrap "[" "]" items)
    | none =>
      let names ← match only with
        | some names => pure names
        | none => r.enumerableNames v
      let mut items := #[]
      for x in names do
        let w ← r.getName v x
        if let some s ← json replacer only gap inner v x w (i :: path) then
          items := items.push (quoted x ++ (if gap.isEmpty then ":" else ": ") ++ s)
      return some (wrap "{" "}" items)

/-- Reads a JSON text. -/
partial def readJson (cs : List Char) : M σ (Value × List Char) := do
  r.burn
  match skip cs with
  | '{' :: cs => do
    let o ← r.object []
    let .obj i := o | return (o, cs)
    match skip cs with
    | '}' :: cs => return (o, cs)
    | cs =>
      let mut rest := cs
      repeat
        let (.str k, rest') ← readJson rest | r.fail .syntaxErrorProto
        let ':' :: rest' := skip rest' | r.fail .syntaxErrorProto
        let (v, rest') ← readJson rest'
        discard (r.define i (.str k) { value := v })
        match skip rest' with
        | ',' :: rest' => rest := rest'
        | '}' :: rest' => return (o, rest')
        | _ => r.fail .syntaxErrorProto
      return (o, rest)
  | '[' :: cs => do
    match skip cs with
    | ']' :: cs => return (← r.array #[], cs)
    | cs =>
      let mut rest := cs
      let mut out := #[]
      repeat
        let (v, rest') ← readJson rest
        out := out.push v
        match skip rest' with
        | ',' :: rest' => rest := rest'
        | ']' :: rest' => return (← r.array out, rest')
        | _ => r.fail .syntaxErrorProto
      return (.undef, rest)
  | '"' :: cs => do
    let (s, cs) ← string cs ""
    return (.str s, cs)
  | 't' :: 'r' :: 'u' :: 'e' :: cs => return (.bool true, cs)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs => return (.bool false, cs)
  | 'n' :: 'u' :: 'l' :: 'l' :: cs => return (.null, cs)
  | c :: cs =>
    if c == '-' || c.isDigit then
      match decimalAt (c :: cs) with
      | some (x, rest) => return (.num x, rest)
      | none => r.fail .syntaxErrorProto
    else r.fail .syntaxErrorProto
  | [] => r.fail .syntaxErrorProto
where
  skip (cs : List Char) : List Char := cs.dropWhile fun c => c == ' ' || c == '\n' || c == '\r' || c == '\t'
  string : List Char → String → M σ (String × List Char)
    | '"' :: cs, out => return (out, cs)
    | '\\' :: c :: cs, out => match c with
      | 'n' => string cs (out.push '\n')
      | 't' => string cs (out.push '\t')
      | 'r' => string cs (out.push '\r')
      | 'b' => string cs (out.push (Char.ofNat 8))
      | 'f' => string cs (out.push (Char.ofNat 12))
      | 'u' =>
        let n := (cs.take 4).foldl (fun n c => n * 16 + digitOf c) 0
        if 0xD800 ≤ n && n ≤ 0xDFFF then unknown "a surrogate in JSON" else string (cs.drop 4) (out.push (Char.ofNat n))
      | c => if c == '"' || c == '\\' || c == '/' then string cs (out.push c) else r.fail .syntaxErrorProto
    | c :: cs, out => if c.toNat < 32 then r.fail .syntaxErrorProto else string cs (out.push c)
    | [], _ => r.fail .syntaxErrorProto

/-- All names of the object and its prototypes that `for`-`in` gives. -/
partial def inNames (v : Value) : M σ (Array String) := do
  match v with
  | .undef | .null | .none => return #[]
  | .obj i =>
    let mut out : Array String := #[]
    let mut seen : Std.HashMap String Unit := {}
    let mut next := some i
    while next.isSome do
      let j := next.getD 0
      let o ← r.obj j
      for k in ← r.ownKeys j do
        if let .str s := k then
          let isListed := match o.props.get? k with | some p => p.enumerable | none => true
          unless seen.contains s do
            seen := seen.insert s ()
            if isListed then out := out.push s
      next := o.proto
    return out
  | v => r.enumerableNames v

end Rt

end

/-! ## The table -/

def onNumber (f : Float → Float) : Body := fun _ r _ args => do return .num (f (← r.num (arg args 0)))

def onText (f : String → String) : Body := fun _ r this _ => do return .str (f (← r.text this))

/-- A part of an array or a String by two relative places. -/
def span {σ : Type} (r : Rt σ) (args : Array Value) (n : Nat) : M σ (Nat × Nat) := do return (← r.place (arg args 0) n 0, ← r.place (arg args 1) n n)

def errorNative (name : String) (k : Known) : Native := ⟨name, fun _ r _ args => r.makeError k args, some fun _ r _ args => r.makeError k args⟩

/-- Looks through an array with a function of the script, from the start or from the end. -/
def search (fromEnd : Bool) (found : Nat → Value → Value) (missing : Value) : Body := fun _ r this args => do
  let f := arg args 0
  r.callback f
  let (i, es) ← r.seen this
  for k in [0:es.size] do
    let j := if fromEnd then es.size - 1 - k else k
    let now := ((← r.elements? (.obj i)).getD #[])
    let v := match now[j]? with | some .none | none => .undef | some v => v
    if truthy (← r.call f (arg args 1) #[v, .num j.toFloat, this]) then return found j v
  return missing

/-- Calls a function with each element that is there. `step` says what its answer means, and may stop. -/
def through {α : Type} (init : α) (step : α → Value → Nat → Value → α × Bool) (last : {σ : Type} → Rt σ → α → M σ Value) : Body := fun _ r this args => do
  let f := arg args 0
  r.callback f
  let (i, es) ← r.seen this
  let mut a := init
  for j in [0:es.size] do
    let now := ((← r.elements? (.obj i)).getD #[])
    match now[j]? with
    | some .none | none => continue
    | some v =>
      let w ← r.call f (arg args 1) #[v, .num j.toFloat, this]
      let (a', stop) := step a v j w
      a := a'
      if stop then return ← last r a
  last r a

def reduce (fromEnd : Bool) : Body := fun _ r this args => do
  let f := arg args 0
  r.callback f
  let (i, es) ← r.seen this
  let mut order := (List.range es.size).filter fun j => match es[j]! with | .none => false | _ => true
  if fromEnd then order := order.reverse
  let mut acc := arg args 1
  if args.size < 2 then
    match order with
    | [] => return ← r.typeError
    | j :: rest => acc := es[j]!; order := rest
  for j in order do
    let now := ((← r.elements? (.obj i)).getD #[])
    match now[j]? with
    | some .none | none => continue
    | some v => acc ← r.call f .undef #[acc, v, .num j.toFloat, this]
  return acc

def arrayMethods : List Native := [
  ⟨"Array.prototype.push", fun _ r this args => do
    match this with
    | .obj i =>
      let n ← r.heap.modifyGet fun h =>
        if h' : i < h.size then
          let o := h[i]
          let h := h.set i default
          match o with
          | ⟨p, .array es, ps, 0⟩ => let es := args.foldl Array.push es; (some es.size, h.set! i ⟨p, .array es, ps, 0⟩)
          | o => (none, h.set! i o)
        else (none, h)
      match n with
      | some n => return .num n.toFloat
      | none => unknown "push on something else"
    | _ => unknown "push on something else", none⟩,
  ⟨"Array.prototype.pop", fun _ r this _ => do
    let (i, es) ← r.own this
    r.setElements i es.pop
    return readAt es (es.size - 1), none⟩,
  ⟨"Array.prototype.shift", fun _ r this _ => do
    let (i, es) ← r.own this
    r.setElements i (es.extract 1 es.size)
    return readAt es 0, none⟩,
  ⟨"Array.prototype.unshift", fun _ r this args => do
    let (i, es) ← r.own this
    r.setElements i (args ++ es)
    return .num (args.size + es.size).toFloat, none⟩,
  ⟨"Array.prototype.slice", fun _ r this args => do
    let (_, es) ← r.seen this
    let (a, b) ← span r args es.size
    r.array (es.extract a b), none⟩,
  ⟨"Array.prototype.splice", fun _ r this args => do
    let (i, es) ← r.own this
    let a ← r.place (arg args 0) es.size 0
    let n ← if args.size == 0 then pure 0 else if args.size == 1 then pure (es.size - a) else do
      let x := toInteger (← r.num (arg args 1))
      pure (if x < 0 then 0 else min (es.size - a) (if x > 1e9 then es.size else x.toUInt64.toNat))
    r.setElements i (es.extract 0 a ++ args.extract 2 args.size ++ es.extract (a + n) es.size)
    r.array (es.extract a (a + n)), none⟩,
  ⟨"Array.prototype.concat", fun _ r this args => do
    let (_, es) ← r.seen this
    let mut out := es
    for a in args do
      match ← r.elements? a with
      | some xs => out := out ++ xs
      | none => out := out.push a
    r.array out, none⟩,
  ⟨"Array.prototype.join", fun _ r this args => do
    let (_, es) ← r.seen this
    let sep ← if isUndef (arg args 0) then pure "," else r.toStr (arg args 0)
    let mut out := ""
    for (e, j) in es.zipIdx do
      if j > 0 then out := out ++ sep
      match e with
      | .undef | .null | .none => pure ()
      | e => out := out ++ (← r.toStr e)
    return .str out, none⟩,
  ⟨"Array.prototype.toString", fun _ r this _ => do
    match ← r.elements? this with
    | some _ => r.call (← r.getName this "join") this #[]
    | none => return .str (← r.tagOf this), none⟩,
  ⟨"Array.prototype.reverse", fun _ r this _ => do
    let (i, es) ← r.own this
    r.setElements i es.reverse
    return this, none⟩,
  ⟨"Array.prototype.indexOf", fun _ r this args => do
    let (_, es) ← r.seen this
    let start ← r.place (arg args 1) es.size 0
    for j in [start:es.size] do if strictEq es[j]! (arg args 0) then return .num j.toFloat
    return .num (-1), none⟩,
  ⟨"Array.prototype.lastIndexOf", fun _ r this args => do
    let (_, es) ← r.seen this
    if args.size > 1 then unknown "lastIndexOf with a start"
    for k in [0:es.size] do if strictEq es[es.size - 1 - k]! (arg args 0) then return .num (es.size - 1 - k).toFloat
    return .num (-1), none⟩,
  ⟨"Array.prototype.includes", fun _ r this args => do
    let (_, es) ← r.seen this
    let start ← r.place (arg args 1) es.size 0
    return .bool ((es.extract start es.size).any fun v => Rt.sameZero v (arg args 0)), none⟩,
  ⟨"Array.prototype.forEach", through () (fun _ _ _ _ => ((), false)) fun _ _ => return .undef, none⟩,
  ⟨"Array.prototype.map", fun _ r this args => do
    let f := arg args 0
    r.callback f
    let (i, es) ← r.seen this
    let mut out := Array.mkEmpty es.size
    for j in [0:es.size] do
      let now := ((← r.elements? (.obj i)).getD #[])
      match now[j]? with
      | some .none | none => out := out.push .none
      | some v => out := out.push (← r.call f (arg args 1) #[v, .num j.toFloat, this])
    r.array out, none⟩,
  ⟨"Array.prototype.filter", through (#[] : Array Value) (fun a v _ w => (if truthy w then a.push v else a, false)) fun r a => r.array a, none⟩,
  ⟨"Array.prototype.some", through false (fun _ _ _ w => (truthy w, truthy w)) fun _ a => return .bool a, none⟩,
  ⟨"Array.prototype.every", through true (fun _ _ _ w => (truthy w, !truthy w)) fun _ a => return .bool a, none⟩,
  ⟨"Array.prototype.reduce", reduce false, none⟩,
  ⟨"Array.prototype.reduceRight", reduce true, none⟩,
  ⟨"Array.prototype.find", search false (fun _ v => v) .undef, none⟩,
  ⟨"Array.prototype.findIndex", search false (fun j _ => .num j.toFloat) (.num (-1)), none⟩,
  ⟨"Array.prototype.findLast", search true (fun _ v => v) .undef, none⟩,
  ⟨"Array.prototype.findLastIndex", search true (fun j _ => .num j.toFloat) (.num (-1)), none⟩,
  ⟨"Array.prototype.sort", fun _ r this args => do
    unless isUndef (arg args 0) do r.callback (arg args 0)
    let (i, es) ← r.own this
    r.setElements i (← r.sortedBy (arg args 0) es)
    return this, none⟩,
  ⟨"Array.prototype.toSorted", fun _ r this args => do
    unless isUndef (arg args 0) do r.callback (arg args 0)
    r.array (← r.sortedBy (arg args 0) (Rt.filled (← r.seen this).2)), none⟩,
  ⟨"Array.prototype.toReversed", fun _ r this _ => do r.array (Rt.filled (← r.seen this).2).reverse, none⟩,
  ⟨"Array.prototype.with", fun _ r this args => do
    let (_, es) ← r.seen this
    let x := toInteger (← r.num (arg args 0))
    let j := if x < 0 then x + es.size.toFloat else x
    if j < 0 || j ≥ es.size.toFloat then r.fail .rangeErrorProto
    r.array ((Rt.filled es).set! j.toUInt64.toNat (arg args 1)), none⟩,
  ⟨"Array.prototype.fill", fun _ r this args => do
    let (i, es) ← r.own this
    let (a, b) ← span r (args.extract 1 args.size) es.size
    r.setElements i (es.mapIdx fun j v => if a ≤ j && j < b then arg args 0 else v)
    return this, none⟩,
  ⟨"Array.prototype.flat", fun _ r this args => do
    let (_, es) ← r.seen this
    r.array (← r.flatten es (← if isUndef (arg args 0) then pure 1 else r.num (arg args 0))), none⟩,
  ⟨"Array.prototype.flatMap", fun _ r this args => do
    r.callback (arg args 0)
    let (_, es) ← r.seen this
    let mut out := #[]
    for (v, j) in es.zipIdx do
      if let .none := v then continue
      out := out.push (← r.call (arg args 0) (arg args 1) #[v, .num j.toFloat, this])
    r.array (← r.flatten out 1), none⟩,
  ⟨"Array.prototype.at", fun _ r this args => do
    let (_, es) ← r.seen this
    let x := toInteger (← r.num (arg args 0))
    let j := if x < 0 then x + es.size.toFloat else x
    if j < 0 || j ≥ es.size.toFloat then return .undef
    return readAt es j.toUInt64.toNat, none⟩,
  ⟨"Array.prototype.keys", fun _ r this _ => do let (i, _) ← r.seen this; r.iterator (.keys i), none⟩,
  ⟨"Array.prototype.entries", fun _ r this _ => do let (i, _) ← r.seen this; r.iterator (.entries i), none⟩,
  ⟨"Array.prototype.values", fun _ r this _ => do let (i, _) ← r.seen this; r.iterator (.values i), none⟩,
  ⟨"Array.isArray", fun _ r _ args => do return .bool (← r.isArray (arg args 0)), none⟩,
  ⟨"Array.of", fun _ r _ args => r.array args, none⟩,
  ⟨"Array.from", fun _ r _ args => do
    let v := arg args 0
    let f := arg args 1
    if isNullish v then r.typeError
    let hasIterator ← match v with
      | .str _ => pure true
      | .obj _ => do pure (!isUndef (← r.get v (.sym 0)))
      | _ => pure false
    let es ← if hasIterator then r.listOf v else match v with
      | .obj _ => do
        let n := toInteger (← r.num (← r.getName v "length"))
        if n > 100000 then unknown "a long array"
        (Array.range (if n < 0 then 0 else n.toUInt64.toNat)).mapM fun i => r.getName v (toString i)
      | _ => pure #[]
    if isUndef f then return ← r.array es
    r.callback f
    let mut out := #[]
    for (e, j) in es.zipIdx do out := out.push (← r.call f (arg args 2) #[e, .num j.toFloat])
    r.array out, none⟩,
  ⟨"Array", makeArray, some makeArray⟩]
where
  makeArray : Body := fun _ r _ args => do
    match args with
    | #[.num x] => match indexOfNumber x with
      | some n => if n > 1000000 then unknown "a long array" else r.array (Array.replicate n .none)
      | none => r.fail .rangeErrorProto
    | args => r.array args

def stringMethods : List Native := [
  ⟨"String.prototype.toString", fun _ r this _ => r.unboxed this, none⟩,
  ⟨"String.prototype.valueOf", fun _ r this _ => r.unboxed this, none⟩,
  ⟨"String.prototype.charAt", fun _ r this args => do
    let s ← r.text this
    let x := toInteger (← r.num (arg args 0))
    if x < 0 || x ≥ (sizeOfText s).toFloat then return .str "" else charAt s x.toUInt64.toNat, none⟩,
  ⟨"String.prototype.at", fun _ r this args => do
    let s ← r.text this
    let x := toInteger (← r.num (arg args 0))
    let n := (sizeOfText s).toFloat
    let j := if x < 0 then x + n else x
    if j < 0 || j ≥ n then return .undef else charAt s j.toUInt64.toNat, none⟩,
  ⟨"String.prototype.charCodeAt", fun _ r this args => do
    let s ← r.text this
    let x := toInteger (← r.num (arg args 0))
    if x < 0 || x ≥ 1e15 then return .num (0.0 / 0.0)
    return .num (match unitAt s x.toUInt64.toNat with | some u => u.toFloat | none => 0.0 / 0.0), none⟩,
  ⟨"String.prototype.codePointAt", fun _ r this args => do
    let s ← r.text this
    let x := toInteger (← r.num (arg args 0))
    if x < 0 || x ≥ 1e15 then return .undef
    let i := x.toUInt64.toNat
    match unitAt s i with
    | none => return .undef
    | some a =>
      if 0xD800 ≤ a && a ≤ 0xDBFF then
        if let some b := unitAt s (i + 1) then return .num (0x10000 + (a - 0xD800) * 0x400 + (b - 0xDC00)).toFloat
      return .num a.toFloat, none⟩,
  ⟨"String.prototype.indexOf", fun _ r this args => do
    let s ← r.text this
    let t ← r.toStr (arg args 0)
    let start := (fun (x : Float) => if x < 0 then 0 else if x > (sizeOfText s).toFloat then sizeOfText s else x.toUInt64.toNat) (toInteger (← r.num (arg args 1)))
    return .num (match Rt.indexText s t start with | some i => i.toFloat | none => -1), none⟩,
  ⟨"String.prototype.lastIndexOf", fun _ r this args => do
    let s ← r.text this
    let t ← r.toStr (arg args 0)
    let x ← r.num (arg args 1)
    let start := if x.isNaN then sizeOfText s else if x < 0 then 0 else min (sizeOfText s) x.toUInt64.toNat
    return .num (match Rt.lastIndexText s t start with | some i => i.toFloat | none => -1), none⟩,
  ⟨"String.prototype.includes", fun _ r this args => do
    let s ← r.text this
    let t ← r.pattern (arg args 0)
    return .bool (Rt.indexText s t (relative (← r.num (arg args 1)) (sizeOfText s))).isSome, none⟩,
  ⟨"String.prototype.startsWith", fun _ r this args => do
    let s ← r.text this
    let t ← r.pattern (arg args 0)
    let a := relative (← r.num (arg args 1)) (sizeOfText s)
    return .bool ((unitsOf s).extract a (a + sizeOfText t) == unitsOf t), none⟩,
  ⟨"String.prototype.endsWith", fun _ r this args => do
    let s ← r.text this
    let t ← r.pattern (arg args 0)
    let b ← r.place (arg args 1) (sizeOfText s) (sizeOfText s)
    let n := sizeOfText t
    return .bool (n ≤ b && (unitsOf s).extract (b - n) b == unitsOf t), none⟩,
  ⟨"String.prototype.slice", fun _ r this args => do
    let s ← r.text this
    let (a, b) ← span r args (sizeOfText s)
    return .str (← slice s a b), none⟩,
  ⟨"String.prototype.substring", fun _ r this args => do
    let s ← r.text this
    let n := sizeOfText s
    let clamp (x : Float) : Nat := let x := toInteger x; if x < 0 then 0 else if x > n.toFloat then n else x.toUInt64.toNat
    let a := clamp (← r.num (arg args 0))
    let b ← if isUndef (arg args 1) then pure n else do pure (clamp (← r.num (arg args 1)))
    return .str (← slice s (min a b) (max a b)), none⟩,
  ⟨"String.prototype.substr", fun _ r this args => do
    let s ← r.text this
    let n := sizeOfText s
    let a ← r.place (arg args 0) n 0
    let k ← if isUndef (arg args 1) then pure n else do
      let x := toInteger (← r.num (arg args 1))
      pure (if x < 0 then 0 else if x > n.toFloat then n else x.toUInt64.toNat)
    return .str (← slice s a (min n (a + k))), none⟩,
  ⟨"String.prototype.split", fun _ r this args => do
    let s ← r.text this
    if isUndef (arg args 0) then return ← r.array #[.str s]
    let t ← r.pattern (arg args 0)
    let parts ← if s.isEmpty && t.isEmpty then pure [] else Rt.splitText s t
    let parts ← if isUndef (arg args 1) then pure parts else do pure (parts.take (toUint32 (← r.num (arg args 1))).toNat)
    r.array (parts.toArray.map .str), none⟩,
  ⟨"String.prototype.trim", onText fun s => .ofList (trimRight (trimLeft s.toList)), none⟩,
  ⟨"String.prototype.trimStart", onText fun s => .ofList (trimLeft s.toList), none⟩,
  ⟨"String.prototype.trimEnd", onText fun s => .ofList (trimRight s.toList), none⟩,
  ⟨"String.prototype.padStart", fun _ r this args => r.padded this args true, none⟩,
  ⟨"String.prototype.padEnd", fun _ r this args => r.padded this args false, none⟩,
  ⟨"String.prototype.repeat", fun _ r this args => do
    let s ← r.text this
    let x := toInteger (← r.num (arg args 0))
    if x < 0 || x.isInf then r.fail .rangeErrorProto
    if x * s.length.toFloat > 1e6 then unknown "a long String"
    return .str (Rt.repeated s x.toUInt64.toNat), none⟩,
  ⟨"String.prototype.replace", fun _ r this args => r.replaced this args false, none⟩,
  ⟨"String.prototype.replaceAll", fun _ r this args => r.replaced this args true, none⟩,
  ⟨"String.prototype.toUpperCase", fun _ r this _ => do
    let s ← r.text this
    if isAscii s then return .str s.toUpper else unknown "letters that aren't ASCII", none⟩,
  ⟨"String.prototype.toLowerCase", fun _ r this _ => do
    let s ← r.text this
    if isAscii s then return .str s.toLower else unknown "letters that aren't ASCII", none⟩,
  ⟨"String.prototype.concat", fun _ r this args => do
    let mut s ← r.text this
    for a in args do s := s ++ (← r.toStr a)
    return .str s, none⟩,
  ⟨"String.fromCharCode", fun _ r _ args => do
    return .str (← ofUnits (← args.mapM fun a => do return (toUint32 (← r.num a)).toNat % 65536)), none⟩,
  ⟨"String.fromCodePoint", fun _ r _ args => do
    let cs ← args.mapM fun a => do
      let x ← r.num a
      if x < 0 || x > 1114111 || x != x.floor then r.fail .rangeErrorProto
      let n := x.toUInt64.toNat
      if 0xD800 ≤ n && n ≤ 0xDFFF then unknown "half of a surrogate pair"
      return Char.ofNat n
    return .str (.ofList cs.toList), none⟩,
  ⟨"String", fun _ r _ args => do
    match (args[0]? : Option Value) with
    | none => return .str ""
    | some (.sym i) => return .str s!"Symbol({(← r.symbols.get).getD (i - 16) ""})"
    | some v => return .str (← r.toStr v), some fun _ r _ args => do
      let s ← if args.size == 0 then pure "" else r.toStr (arg args 0)
      r.alloc { proto := some Known.stringProto.at, kind := .box (.str s) }⟩]

def nan : Float := 0.0 / 0.0

def parseIntOf (s : String) (radix : Float) : Float :=
  let cs := trimLeft s.toList
  let (neg, cs) := match cs with | '-' :: cs => (true, cs) | '+' :: cs => (false, cs) | cs => (false, cs)
  let radix := (toUint32 radix).toNat
  let (radix, cs) := match cs with
    | '0' :: 'x' :: ds | '0' :: 'X' :: ds => if radix == 0 || radix == 16 then (16, ds) else (radix, cs)
    | _ => (if radix == 0 then 10 else radix, cs)
  if radix < 2 || radix > 36 then nan else
  let ds := cs.takeWhile fun c => digitOf c < radix
  if ds.isEmpty then nan else
  let x := Facts.Syntax.floatOf (ds.foldl (fun n c => n * radix + digitOf c) 0) 0
  if neg then -x else x

def parseInt : Body := fun _ r _ args => do return .num (parseIntOf (← r.toStr (arg args 0)) (← r.num (arg args 1)))

def parseFloat : Body := fun _ r _ args => do return .num (match decimalAt (trimLeft (← r.toStr (arg args 0)).toList) with | some (x, _) => x | none => nan)

def numberMethods : List Native := [
  ⟨"Number.prototype.toString", fun _ r this args => do
    let .num x ← r.unboxed this | r.typeError
    let radix ← if isUndef (arg args 0) then pure 10 else r.num (arg args 0)
    if radix < 2 || radix > 36 then r.fail .rangeErrorProto
    return .str (← Rt.inRadix x radix.toUInt64.toNat), none⟩,
  ⟨"Number.prototype.valueOf", fun _ r this _ => r.unboxed this, none⟩,
  ⟨"Number.prototype.toFixed", fun _ r this args => do
    let .num x ← r.unboxed this | r.typeError
    let f := toInteger (← r.num (arg args 0))
    if f < 0 || f > 100 then r.fail .rangeErrorProto
    return .str (if x.isFinite && x.abs < 1e21 then Rt.fixed x f.toUInt64.toNat else numberToString x), none⟩,
  ⟨"Number.isInteger", fun _ _ _ args => return .bool (match arg args 0 with | .num x => x.isFinite && x == x.floor | _ => false), none⟩,
  ⟨"Number.isSafeInteger", fun _ _ _ args => return .bool (match arg args 0 with | .num x => x.isFinite && x == x.floor && x.abs ≤ 9007199254740991 | _ => false), none⟩,
  ⟨"Number.isFinite", fun _ _ _ args => return .bool (match arg args 0 with | .num x => x.isFinite | _ => false), none⟩,
  ⟨"Number.isNaN", fun _ _ _ args => return .bool (match arg args 0 with | .num x => x.isNaN | _ => false), none⟩,
  ⟨"Number.parseInt", parseInt, none⟩,
  ⟨"Number.parseFloat", parseFloat, none⟩,
  ⟨"Number", fun _ r _ args => do
    if args.size == 0 then return .num 0
    match ← r.toNumeric (arg args 0) with
    | .big n => return .num (.ofInt n)
    | v => return v, some fun _ r _ args => do
      let x ← if args.size == 0 then pure 0 else r.num (arg args 0)
      r.alloc { proto := some Known.numberProto.at, kind := .box (.num x) }⟩,
  ⟨"parseInt", parseInt, none⟩,
  ⟨"parseFloat", parseFloat, none⟩,
  ⟨"isNaN", fun _ r _ args => do return .bool (← r.num (arg args 0)).isNaN, none⟩,
  ⟨"isFinite", fun _ r _ args => do return .bool (← r.num (arg args 0)).isFinite, none⟩,
  ⟨"Boolean", fun _ _ _ args => return .bool (truthy (arg args 0)), some fun _ r _ args => r.alloc { proto := some Known.booleanProto.at, kind := .box (.bool (truthy (arg args 0))) }⟩,
  ⟨"Boolean.prototype.toString", fun _ r this _ => do return .str (← r.toStr (← r.unboxed this)), none⟩,
  ⟨"Boolean.prototype.valueOf", fun _ r this _ => r.unboxed this, none⟩,
  ⟨"BigInt", fun _ r _ args => do
    match ← r.toPrimitive (arg args 0) .number with
    | .num x => if x.isFinite && x == x.floor then let (m, e) := partsOfFloat x; return .big (if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat) else r.fail .rangeErrorProto
    | .big n => return .big n
    | .bool b => return .big (if b then 1 else 0)
    | .str s => match s.toInt? with | some n => return .big n | none => unknown "a BigInt from a text"
    | _ => r.typeError, none⟩,
  ⟨"BigInt.prototype.toString", fun _ r this args => do
    let .big n ← r.unboxed this | r.typeError
    let radix ← if isUndef (arg args 0) then pure 10 else r.num (arg args 0)
    if radix < 2 || radix > 36 then r.fail .rangeErrorProto
    return .str ((if n < 0 then "-" else "") ++ Rt.digitsOf n.natAbs radix.toUInt64.toNat), none⟩]

def rounded (x : Float) : Float := if x.isNaN || x.isInf || x.abs ≥ 4503599627370496 then x else let y := (x + 0.5).floor; let y := if y - x > 0.5 then y - 1 else y; if y == 0 && x < 0 then -0.0 else y

def mathMethods : List Native := [
  ⟨"Math.abs", onNumber Float.abs, none⟩, ⟨"Math.floor", onNumber Float.floor, none⟩, ⟨"Math.ceil", onNumber Float.ceil, none⟩, ⟨"Math.round", onNumber rounded, none⟩,
  ⟨"Math.trunc", onNumber fun x => if x.isNaN || x.isInf then x else truncate x, none⟩, ⟨"Math.sign", onNumber fun x => if x > 0 then 1 else if x < 0 then -1 else x, none⟩,
  ⟨"Math.sqrt", onNumber Float.sqrt, none⟩, ⟨"Math.cbrt", onNumber Float.cbrt, none⟩, ⟨"Math.sin", onNumber Float.sin, none⟩, ⟨"Math.cos", onNumber Float.cos, none⟩,
  ⟨"Math.tan", onNumber Float.tan, none⟩, ⟨"Math.asin", onNumber Float.asin, none⟩, ⟨"Math.acos", onNumber Float.acos, none⟩, ⟨"Math.atan", onNumber Float.atan, none⟩,
  ⟨"Math.exp", onNumber Float.exp, none⟩, ⟨"Math.log", onNumber Float.log, none⟩, ⟨"Math.log2", onNumber Float.log2, none⟩, ⟨"Math.log10", onNumber Float.log10, none⟩,
  ⟨"Math.sinh", onNumber Float.sinh, none⟩, ⟨"Math.cosh", onNumber Float.cosh, none⟩, ⟨"Math.tanh", onNumber Float.tanh, none⟩,
  ⟨"Math.atan2", fun _ r _ args => do return .num (Float.atan2 (← r.num (arg args 0)) (← r.num (arg args 1))), none⟩,
  ⟨"Math.pow", fun _ r _ args => do return .num (power (← r.num (arg args 0)) (← r.num (arg args 1))), none⟩,
  ⟨"Math.imul", fun _ r _ args => do return .num (ofInt32 (toUint32 (← r.num (arg args 0)) * toUint32 (← r.num (arg args 1)))), none⟩,
  ⟨"Math.clz32", onNumber fun x => let n := (toUint32 x).toNat; if n == 0 then 32 else (31 - n.log2).toFloat, none⟩,
  ⟨"Math.fround", onNumber fun x => x.toFloat32.toFloat, none⟩,
  ⟨"Math.max", fun _ r _ args => do return .num ((← args.mapM r.num).foldl (fun a b => if a.isNaN || b.isNaN then nan else if a < b || (a == 0 && b == 0 && 1.0 / a < 0) then b else a) (-1.0 / 0.0)), none⟩,
  ⟨"Math.min", fun _ r _ args => do return .num ((← args.mapM r.num).foldl (fun a b => if a.isNaN || b.isNaN then nan else if b < a || (a == 0 && b == 0 && 1.0 / b < 0) then b else a) (1.0 / 0.0)), none⟩,
  ⟨"Math.hypot", fun _ r _ args => do return .num ((← args.mapM r.num).foldl (fun a b => a + b * b) 0).sqrt, none⟩]

def objectMethods : List Native := [
  ⟨"Object.keys", fun _ r _ args => do r.array ((← r.enumerableNames (arg args 0)).map .str), none⟩,
  ⟨"Object.values", fun _ r _ args => do r.array (← (← r.enumerableNames (arg args 0)).mapM (r.getName (arg args 0))), none⟩,
  ⟨"Object.entries", fun _ r _ args => do r.array (← (← r.enumerableNames (arg args 0)).mapM fun x => do r.array #[.str x, ← r.getName (arg args 0) x]), none⟩,
  ⟨"Object.assign", fun _ r _ args => do
    let o ← r.toObject (arg args 0)
    for s in args.extract 1 args.size do
      if isNullish s then continue
      for x in ← r.enumerableNames s do r.setName o x (← r.getName s x)
    return o, none⟩,
  ⟨"Object.fromEntries", fun _ r _ args => do
    let o ← r.object []
    let .obj i := o | return o
    for e in ← r.listOf (arg args 0) do
      discard (r.define i (← r.toKey (← r.getName e "0")) { value := ← r.getName e "1" })
    return o, none⟩,
  ⟨"Object.create", fun _ r _ args => do
    unless isUndef (arg args 1) do unknown "Object.create with properties"
    match arg args 0 with
    | .obj i => r.alloc { proto := some i }
    | .null => r.alloc { proto := none }
    | _ => r.typeError, none⟩,
  ⟨"Object.getPrototypeOf", fun _ r _ args => do
    match ← r.toObject (arg args 0) with
    | .obj i => return match (← r.obj i).proto with | some j => .obj j | none => .null
    | _ => r.typeError, none⟩,
  ⟨"Object.setPrototypeOf", fun _ r _ args => do
    match arg args 0, arg args 1 with
    | .obj i, .obj j => r.heap.modify fun h => h.modify i fun o => { o with proto := some j }
    | .obj i, .null => r.heap.modify fun h => h.modify i fun o => { o with proto := none }
    | _, _ => r.typeError
    return arg args 0, none⟩,
  ⟨"Object.defineProperty", fun _ r _ args => do
    let .obj i := arg args 0 | r.typeError
    let k ← r.toKey (arg args 1)
    unless ← r.define i k (← r.descriptorOf (arg args 2) (← r.getOwn i k)) do unknown "a property that can't be defined"
    return arg args 0, none⟩,
  ⟨"Object.defineProperties", fun _ r _ args => do
    let .obj i := arg args 0 | r.typeError
    for x in ← r.enumerableNames (arg args 1) do
      unless ← r.define i (.str x) (← r.descriptorOf (← r.getName (arg args 1) x) (← r.getOwn i (.str x))) do unknown "a property that can't be defined"
    return arg args 0, none⟩,
  ⟨"Object.getOwnPropertyNames", fun _ r _ args => do
    let .obj i ← r.toObject (arg args 0) | r.typeError
    if ← r.isCallable (.obj i) then unknown "the properties of a function"
    let names := (← r.ownKeys i).filterMap fun | .str s => some (Value.str s) | _ => none
    r.array (if ← r.isArray (.obj i) then names.push (.str "length") else names), none⟩,
  ⟨"Object.freeze", fun _ r _ args => do
    if let .obj i := arg args 0 then
      r.heap.modify fun h => h.modify i fun o => { o with level := 3, props := .ofList (o.props.items.toList.map fun (k, p) => (k, { p with writable := false, configurable := false })) }
    return arg args 0, none⟩,
  ⟨"Object.seal", fun _ r _ args => do
    if let .obj i := arg args 0 then
      r.heap.modify fun h => h.modify i fun o => { o with level := max o.level 2, props := .ofList (o.props.items.toList.map fun (k, p) => (k, { p with configurable := false })) }
    return arg args 0, none⟩,
  ⟨"Object.preventExtensions", fun _ r _ args => do
    if let .obj i := arg args 0 then r.heap.modify fun h => h.modify i fun o => { o with level := max o.level 1 }
    return arg args 0, none⟩,
  ⟨"Object.isFrozen", fun _ r _ args => do match arg args 0 with | .obj i => return .bool ((← r.obj i).level ≥ 3) | _ => return .bool true, none⟩,
  ⟨"Object.is", fun _ _ _ args => return .bool (match arg args 0, arg args 1 with
    | .num x, .num y => (x.isNaN && y.isNaN) || (x == y && (x != 0 || (1.0 / x < 0) == (1.0 / y < 0)))
    | a, b => strictEq a b), none⟩,
  ⟨"Object.hasOwn", fun _ r _ args => do
    let .obj i ← r.toObject (arg args 0) | r.typeError
    return .bool (← r.getOwn i (← r.toKey (arg args 1))).isSome, none⟩,
  ⟨"Object.groupBy", fun _ r _ args => do
    let o ← r.alloc { proto := none }
    let .obj i := o | return o
    for (v, j) in (← r.listOf (arg args 0)).zipIdx do
      let k ← r.toKey (← r.call (arg args 1) .undef #[v, .num j.toFloat])
      match (← r.obj i).props.get? k with
      | some p => if let .obj a := p.value then discard (r.define a (.str (toString ((← r.elements? p.value).getD #[]).size)) { value := v })
      | none => discard (r.define i k { value := ← r.array #[v] })
    return o, none⟩,
  ⟨"Object", fun _ r _ args => make r args, some fun _ r _ args => make r args⟩,
  ⟨"Object.prototype.hasOwnProperty", fun _ r this args => do
    let k ← r.toKey (arg args 0)
    let .obj i ← r.toObject this | r.typeError
    return .bool (← r.getOwn i k).isSome, none⟩,
  ⟨"Object.prototype.propertyIsEnumerable", fun _ r this args => do
    let k ← r.toKey (arg args 0)
    let .obj i ← r.toObject this | r.typeError
    return .bool ((← r.getOwn i k).any (·.enumerable)), none⟩,
  ⟨"Object.prototype.isPrototypeOf", fun _ r this args => do
    let (.obj p, .obj i) := (this, arg args 0) | return .bool false
    return .bool (← up r p (← r.obj i).proto), none⟩,
  ⟨"Object.prototype.toString", fun _ r this _ => do return .str (← r.tagOf this), none⟩,
  ⟨"Object.prototype.valueOf", fun _ r this _ => r.toObject this, none⟩]
where
  make {σ : Type} (r : Rt σ) (args : Array Value) : M σ Value := if isNullish (arg args 0) then r.object [] else r.toObject (arg args 0)
  up {σ : Type} (r : Rt σ) (p : Nat) (o : Option Nat) : M σ Bool := do
    let mut next := o
    while next.isSome do
      if next == some p then return true
      next := (← r.obj (next.getD 0)).proto
    return false

def functionMethods : List Native := [
  ⟨"Function.prototype.call", fun _ r this args => r.call this (arg args 0) (args.extract 1 args.size), none⟩,
  ⟨"Function.prototype.apply", fun _ r this args => do
    let as ← match arg args 1 with
      | .undef | .null => pure #[]
      | v => do match ← r.elements? v with | some es => pure (Rt.filled es) | none => unknown "arguments that are no array"
    r.call this (arg args 0) as, none⟩,
  ⟨"Function.prototype.bind", fun _ r this args => do
    r.callback this
    r.alloc { proto := some Known.functionProto.at, kind := .bound this (arg args 0) (args.extract 1 args.size) }, none⟩,
  ⟨"Function.prototype.toString", fun _ _ _ _ => unknown "the text of a function", none⟩,
  errorNative "Error" .errorProto, errorNative "TypeError" .typeErrorProto, errorNative "RangeError" .rangeErrorProto, errorNative "ReferenceError" .referenceErrorProto,
  errorNative "SyntaxError" .syntaxErrorProto, errorNative "EvalError" .evalErrorProto, errorNative "URIError" .uriErrorProto,
  ⟨"Error.prototype.toString", fun _ r this _ => do
    let n ← r.getName this "name"
    let m ← r.getName this "message"
    let n ← if isUndef n then pure "Error" else r.toStr n
    let m ← if isUndef m then pure "" else r.toStr m
    return .str (if n.isEmpty then m else if m.isEmpty then n else n ++ ": " ++ m), none⟩]

def makeMap (isMap : Bool) (weak : Bool := false) : Body := fun _ r _ args => do
  let k : Known := if weak then (if isMap then .weakMapProto else .weakSetProto) else if isMap then .mapProto else .setProto
  let mut m : Entries := {}
  match arg args 0 with
  | .undef | .null => pure ()
  | v =>
    for e in ← r.listOf v do
      if isMap then
        let .obj _ := e | r.typeError
        m := Rt.put m (← r.getName e "0") (← r.getName e "1")
      else m := Rt.put m e e
  r.alloc { proto := some k.at, kind := if weak then .weak m else if isMap then .map m else .set m }

def collectionMethods (T : String) (isMap weak : Bool) : List Native :=
  [⟨T, fun _ r _ _ => r.typeError, some (makeMap isMap weak)⟩,
   ⟨T ++ ".prototype.has", fun _ r this args => do return .bool ((← r.entriesOf this).2.index.contains (sameOf (arg args 0))), none⟩,
   ⟨T ++ ".prototype.delete", fun _ r this args => do
      let (i, m) ← r.entriesOf this
      let has := m.index.contains (sameOf (arg args 0))
      r.changeEntries i (Rt.removed · (arg args 0))
      return .bool has, none⟩] ++
  (if isMap then
    [⟨T ++ ".prototype.get", fun _ r this args => do
        let (_, m) ← r.entriesOf this
        return match m.index[sameOf (arg args 0)]? with | some j => (m.items.getD j (.none, .undef)).2 | none => .undef, none⟩,
     ⟨T ++ ".prototype.set", fun _ r this args => do
        let (i, _) ← r.entriesOf this
        r.changeEntries i (Rt.put · (arg args 0) (arg args 1))
        return this, none⟩]
  else
    [⟨T ++ ".prototype.add", fun _ r this args => do
        let (i, _) ← r.entriesOf this
        r.changeEntries i (Rt.put · (arg args 0) (arg args 0))
        return this, none⟩]) ++
  (if weak then [] else
    [⟨T ++ ".prototype.clear", fun _ r this _ => do let (i, _) ← r.entriesOf this; r.changeEntries i (fun _ => {}); return .undef, none⟩,
     ⟨T ++ ".prototype.forEach", fun _ r this args => r.forEntries this (arg args 0) (arg args 1), none⟩,
     ⟨T ++ ".prototype.get size", fun _ r this _ => do return .num (← r.entriesOf this).2.index.size.toFloat, none⟩,
     ⟨T ++ ".prototype.keys", fun _ r this _ => do let (i, _) ← r.entriesOf this; r.iterator (.mapKeys i), none⟩,
     ⟨T ++ ".prototype.values", fun _ r this _ => do let (i, _) ← r.entriesOf this; r.iterator (.mapValues i), none⟩,
     ⟨T ++ ".prototype.entries", fun _ r this _ => do let (i, _) ← r.entriesOf this; r.iterator (.mapEntries i), none⟩])

def promiseMethods : List Native := [
  ⟨"Promise", fun _ r _ _ => r.typeError, some fun _ r _ args => do
    unless ← r.isCallable (arg args 0) do r.typeError
    let (id, p) ← r.newPromise
    let ok ← r.alloc { proto := some Known.functionProto.at, kind := .settler id true }
    let bad ← r.alloc { proto := some Known.functionProto.at, kind := .settler id false }
    tryCatch (discard (r.call (arg args 0) .undef #[ok, bad])) fun
      | .thrown e => do unless (← r.promises.get)[id]!.isDecided do r.settle id .rejected e
      | e => throw e
    return p⟩,
  ⟨"Promise.resolve", fun _ r _ args => do return (← r.promiseFor (arg args 0)).2, none⟩,
  ⟨"Promise.reject", fun _ r _ args => do return (← r.newPromise { status := .rejected, value := arg args 0, isDecided := true }).2, none⟩,
  ⟨"Promise.all", fun _ r _ args => r.gather args 0, none⟩,
  ⟨"Promise.allSettled", fun _ r _ args => r.gather args 1, none⟩,
  ⟨"Promise.any", fun _ r _ args => r.gather args 2, none⟩,
  ⟨"Promise.race", fun _ r _ args => r.gather args 3, none⟩,
  ⟨"Promise.prototype.then", fun _ r this args => do
    let some id ← r.promise? this | r.typeError
    r.thenOf id (arg args 0) (arg args 1), none⟩,
  ⟨"Promise.prototype.catch", fun _ r this args => do
    let some id ← r.promise? this | r.typeError
    r.thenOf id .undef (arg args 0), none⟩,
  ⟨"Promise.prototype.finally", fun _ r this args => do
    let some id ← r.promise? this | r.typeError
    let f := arg args 0
    unless ← r.isCallable f do return ← r.thenOf id f f
    let (new, p) ← r.newPromise
    -- The value passes, after what the function gives.
    let after (status : Status) (v : Value) : M _ Unit := r.orReject new do
      let (q, _) ← r.promiseFor (← r.call f .undef #[])
      let (mid, _) ← r.newPromise
      r.subscribe q (fun _ => r.settle mid status v) (r.settle mid .rejected)
      let (last, _) ← r.newPromise
      r.subscribe mid (r.settle last .fulfilled) (r.settle last .rejected)
      r.subscribe last (r.settle new .fulfilled) (r.settle new .rejected)
    r.subscribe id (after .fulfilled) (after .rejected)
    return p, none⟩,
  ⟨"%GeneratorPrototype%.next", fun _ r this args => step r this (.next (arg args 0)), none⟩,
  ⟨"%GeneratorPrototype%.throw", fun _ r this args => step r this (.throw_ (arg args 0)), none⟩,
  ⟨"%GeneratorPrototype%.return", fun _ r this args => step r this (.return_ (arg args 0)), none⟩]
where
  step {σ : Type} (r : Rt σ) (this : Value) (how : Resume) : M σ Value := do
    let .obj i := this | r.typeError
    let .generator g := (← r.obj i).kind | r.typeError
    match ← r.resume g how with
    | .yielded v => r.object [("value", v), ("done", .bool false)]
    | .finished v => r.object [("value", v), ("done", .bool true)]

def otherMethods : List Native := [
  ⟨"JSON.stringify", fun _ r _ args => do
    let gap ← match arg args 2 with
      | .num x => pure (Rt.repeated " " (min 10 (if x < 1 then 0 else x.toUInt64.toNat)))
      | .str s => pure (s.take 10).toString
      | _ => pure ""
    let only ← match ← r.elements? (arg args 1) with
      | some es => do pure (some (← es.mapM r.toStr))
      | none => pure none
    let holder ← r.object [("", arg args 0)]
    match ← r.json (arg args 1) only gap "" holder "" (arg args 0) [] with
    | some s => return .str s
    | none => return .undef, none⟩,
  ⟨"JSON.parse", fun _ r _ args => do
    unless isUndef (arg args 1) do unknown "JSON.parse with a function"
    let (v, rest) ← r.readJson (← r.toStr (arg args 0)).toList
    unless rest.all (fun c => c == ' ' || c == '\n' || c == '\r' || c == '\t') do r.fail .syntaxErrorProto
    return v, none⟩,
  ⟨"Symbol", fun _ r _ args => do
    let s ← if isUndef (arg args 0) then pure "" else r.toStr (arg args 0)
    r.symbols.modifyGet fun t => (.sym (t.size + 16), t.push s), none⟩,
  ⟨"Symbol.prototype.toString", fun _ r this _ => do
    let .sym i ← r.unboxed this | r.typeError
    if i < 16 then unknown "the name of a Symbol"
    return .str s!"Symbol({(← r.symbols.get).getD (i - 16) ""})", none⟩,
  ⟨"Symbol.prototype.get description", fun _ r this _ => do
    let .sym i ← r.unboxed this | r.typeError
    if i < 16 then unknown "the name of a Symbol"
    return .str ((← r.symbols.get).getD (i - 16) ""), none⟩,
  ⟨"%ArrayIteratorPrototype%.next", fun _ r this _ => do
    let .obj i := this | r.typeError
    match ← r.advance i with
    | some v => r.object [("value", v), ("done", .bool false)]
    | none => r.object [("value", .undef), ("done", .bool true)], none⟩,
  ⟨"%IteratorPrototype%.@@iterator", fun _ _ this _ => return this, none⟩,
  ⟨"String.prototype.@@iterator", fun _ r this _ => do r.iterator (.text (← r.text this)), none⟩,
  ⟨"print", fun _ r _ args => do
    -- Engines show more of more arguments, so nobody gets used to them.
    unless args.size == 1 do unknown "print with several things"
    r.append (← r.toStr (arg args 0))
    return .undef, none⟩,
  -- What a part of the script is, for the search.
  ⟨"%probe", fun _ r _ args => do
    let v := arg args 1
    if let .num n := arg args 0 then
      let n := n.toUInt64.toNat
      r.probes.modify fun ps =>
        let ps := if n < ps.size then ps else ps ++ Array.replicate (n + 64 - ps.size) .never
        ps.modify n fun
          | .never => match v with | .obj _ | .sym _ => .changing | v => .always v
          | .always w => if sameOf v == sameOf w then .always w else .changing
          | .changing => .changing
    return v, none⟩,
  ⟨"document.getElementById", fun _ r this args => do
    let .obj _ := this | r.typeError
    if (← r.toStr (arg args 0)) == "button" then r.getName this "%button" else return .null, none⟩,
  ⟨"button.addEventListener", fun _ r this args => do
    let .obj _ := this | unknown "addEventListener on something else"
    let .str "click" := arg args 0 | unknown "another event"
    unless ← r.isCallable (arg args 1) do unknown "a listener that is no function"
    unless isUndef (arg args 2) do unknown "a listener with options"
    unless (← r.listeners.get).any (strictEq (arg args 1)) do r.listeners.modify (·.push (arg args 1))
    return .undef, none⟩,
  ⟨"button.set textContent", fun _ r _ args => do r.append (← r.toStr (arg args 0)); return .undef, none⟩]

def natives : Array Native := (arrayMethods ++ stringMethods ++ numberMethods ++ mathMethods ++ objectMethods ++ functionMethods ++ collectionMethods "Map" true false ++
  collectionMethods "Set" false false ++ collectionMethods "WeakMap" true true ++ collectionMethods "WeakSet" false true ++ promiseMethods ++ otherMethods).toArray

/-! ## The objects that are there from the start -/

/-- The prototypes by their names, in the order of `Known`. -/
def knownNames : List (String × Option Known) := [
  ("Object.prototype", none), ("Function.prototype", some .objectProto), ("Array.prototype", some .objectProto), ("String.prototype", some .objectProto),
  ("Number.prototype", some .objectProto), ("Boolean.prototype", some .objectProto), ("Symbol.prototype", some .objectProto), ("BigInt.prototype", some .objectProto),
  ("%IteratorPrototype%", some .objectProto), ("%ArrayIteratorPrototype%", some .iteratorProto), ("Map.prototype", some .objectProto), ("Set.prototype", some .objectProto),
  ("%GeneratorPrototype%", some .iteratorProto),
  ("WeakMap.prototype", some .objectProto), ("WeakSet.prototype", some .objectProto), ("Promise.prototype", some .objectProto), ("RegExp.prototype", some .objectProto),
  ("Date.prototype", some .objectProto), ("Error.prototype", some .objectProto), ("TypeError.prototype", some .errorProto), ("RangeError.prototype", some .errorProto),
  ("ReferenceError.prototype", some .errorProto), ("SyntaxError.prototype", some .errorProto), ("EvalError.prototype", some .errorProto), ("URIError.prototype", some .errorProto)]

def wellKnownSymbols : List (String × Nat) := [("iterator", 0), ("asyncIterator", 1), ("hasInstance", 2), ("toPrimitive", 3), ("toStringTag", 4)]

/-- The heap at the start, and the global names. -/
def start : Array Obj × Std.HashMap String Value := Id.run do
  let mut heap : Array Obj := (knownNames.map fun (n, p) => ({ proto := p.map Known.at, kind := if n == "Array.prototype" then .array #[] else .plain } : Obj)).toArray
  let mut names : Std.HashMap String Nat := .ofList (knownNames.zipIdx.map fun (p, i) => (p.1, i))
  let mut globals : Std.HashMap String Value := {}
  let hidden (v : Value) : Property := { value := v, enumerable := false }
  for ns in ["Math", "JSON", "document", "button"] do
    names := names.insert ns heap.size
    heap := heap.push { proto := some Known.objectProto.at }
  let order := (natives.toList.zipIdx.map fun (n, i) => (n.name, i)).mergeSort fun a b => (a.1.splitOn ".").length ≤ (b.1.splitOn ".").length
  for (name, id) in order do
    let parts := name.splitOn "."
    let last := parts.getLastD ""
    let owner := ".".intercalate parts.dropLast
    let f : Obj := { proto := some Known.functionProto.at, kind := .native id }
    let v : Value := .obj heap.size
    names := names.insert name heap.size
    heap := heap.push f
    if owner.isEmpty then
      if last != "print" && last != "%probe" then globals := globals.insert last v
      -- A constructor has its prototype.
      if let some p := names[name ++ ".prototype"]? then
        heap := heap.modify (heap.size - 1) fun o => { o with props := o.props.set (.str "prototype") { value := .obj p, writable := false, enumerable := false, configurable := false } }
        heap := heap.modify p fun o => { o with props := o.props.set (.str "constructor") (hidden v) }
    else if let some o := names[owner]? then
      let isPage := owner == "document" || owner == "button"
      let (key, prop) : Key × Property :=
        if last == "@@iterator" then (.sym 0, hidden v)
        else if last.startsWith "get " then (.str (last.drop 4).toString, { value := v, isAccessor := true, enumerable := false })
        else if last.startsWith "set " then (.str (last.drop 4).toString, { value := .undef, setter := v, isAccessor := true })
        else (.str last, if isPage then { value := v } else hidden v)
      heap := heap.modify o fun o => { o with props := match o.props.get? key with
        | some old => if old.isAccessor && prop.isAccessor then o.props.set key { old with setter := if isUndef prop.setter then old.setter else prop.setter, value := if isUndef prop.value then old.value else prop.value }
          else o.props.set key prop
        | none => o.props.set key prop }
  let add (o : String) (ps : List (Key × Property)) (heap : Array Obj) : Array Obj := match names[o]? with
    | some i => heap.modify i fun o => { o with props := ps.foldl (fun t (k, p) => t.set k p) o.props }
    | none => heap
  let fixed (v : Value) : Property := { value := v, writable := false, enumerable := false, configurable := false }
  let methodOf (x : String) : Value := match names[x]? with | some i => .obj i | none => .undef
  heap := add "Array.prototype" [(.sym 0, hidden (methodOf "Array.prototype.values"))] heap
  heap := add "Map.prototype" [(.sym 0, hidden (methodOf "Map.prototype.entries")), (.sym 4, { value := .str "Map", writable := false, enumerable := false })] heap
  heap := add "Set.prototype" [(.sym 0, hidden (methodOf "Set.prototype.values")), (.str "keys", hidden (methodOf "Set.prototype.values")), (.sym 4, { value := .str "Set", writable := false, enumerable := false })] heap
  heap := add "Math" ([("PI", 3.141592653589793), ("E", 2.718281828459045), ("LN2", 0.6931471805599453), ("LN10", 2.302585092994046), ("LOG2E", 1.4426950408889634), ("LOG10E", 0.4342944819032518),
    ("SQRT2", 1.4142135623730951), ("SQRT1_2", 0.7071067811865476)].map fun (k, v) => (.str k, fixed (.num v))) heap
  heap := add "Number" ([("MAX_SAFE_INTEGER", 9007199254740991), ("MIN_SAFE_INTEGER", -9007199254740991), ("EPSILON", 2.220446049250313e-16), ("POSITIVE_INFINITY", 1.0 / 0.0),
    ("NEGATIVE_INFINITY", -1.0 / 0.0), ("NaN", nan), ("MAX_VALUE", 1.7976931348623157e308), ("MIN_VALUE", 5e-324)].map fun (k, v) => (.str k, fixed (.num v))) heap
  heap := add "Symbol" (wellKnownSymbols.map fun (k, i) => (.str k, fixed (.sym i))) heap
  for (e, _) in knownNames.drop Known.errorProto.at do
    let name := ((e.splitOn ".").headD "")
    heap := add e [(.str "name", hidden (.str name)), (.str "message", hidden (.str ""))] heap
  heap := add "document" [(.str "%button", { value := methodOf "button", enumerable := false })] heap
  for x in ["Math", "JSON"] do globals := globals.insert x (methodOf x)
  globals := globals.insert "undefined" .undef
  globals := globals.insert "NaN" (.num nan)
  globals := globals.insert "Infinity" (.num (1.0 / 0.0))
  globals := globals.insert "%probe" (methodOf "%probe")
  globals := globals.insert "%print" (methodOf "print")
  globals := globals.insert "%document" (methodOf "document")
  globals := globals.insert "%button" (methodOf "button")
  return (heap, globals)

end Minify.Search.Quick
