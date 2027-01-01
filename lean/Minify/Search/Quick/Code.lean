import Minify.Search.Usage
import Minify.Search.Quick.Costs

/-!
# A quick evaluator: scripts

A script becomes functions of Lean that are called to run it (spec 040 FR4). Each block with variables of its own has a frame, and a function sees a list of these from
the inside out. Generators and async functions aren't known here.
-/

namespace Minify.Search.Quick

open Facts.Syntax
open Facts (Source)

/-- How a statement ends. -/
inductive Done where
  | normal
  | ret (v : Value)
  | brk (label : Option String)
  | cont (label : Option String)
deriving Inhabited

abbrev Env := List Nat
abbrev Code (σ : Type) := Env → M σ Value
abbrev Act (σ : Type) := Env → M σ Done

/-- A function of the script: it gets its frames, *this*, itself, `new.target` and its arguments. -/
structure FuncCode (σ : Type) where
  run : Env → Value → Value → Value → Array Value → M σ Value

instance {σ : Type} : Inhabited (FuncCode σ) := ⟨⟨fun _ _ _ _ _ => throw (.unknown "no code")⟩⟩

structure World (σ : Type) extends State σ where
  codes : ST.Ref σ (Array (FuncCode σ))

/-- How deep calls can go. A run that goes deeper isn't known. -/
def deepest : Nat := 1500

section
variable {σ : Type}

def World.with_ (w : World σ) (call : Value → Value → Array Value → M σ Value) (construct : Value → Array Value → Value → M σ Value) : Rt σ :=
  { toState := w.toState, call, construct }

/-- Something that is done one call deeper. When it throws, who catches that puts the depth right. -/
def World.deeper {α : Type} (w : World σ) (act : M σ α) : M σ α := do
  let d ← w.depth.get
  if d ≥ deepest then unknown "many calls inside of each other"
  w.depth.set (d + 1)
  let a ← act
  w.depth.set d
  return a

/-- What an act throws that the script can catch. -/
def World.caught {α : Type} (w : World σ) (act : M σ α) : M σ (Except Value α) := do
  let d ← w.depth.get
  tryCatch (Except.ok <$> act) fun
    | .thrown v => do w.depth.set d; return .error v
    | e => throw e

mutual

partial def World.call (w : World σ) (f this : Value) (args : Array Value) : M σ Value := do
  let r := w.with_ w.call w.construct
  let .obj i := f | r.typeError
  match (← w.heap.get)[i]!.kind with
  | .func c =>
    r.burn
    if c.isClass then r.typeError
    w.deeper ((← w.codes.get)[c.code]!.run c.env this f .undef args)
  | .native id =>
    r.burn
    r.spend (← costOfNative w.toState id this args)
    natives[id]!.run σ r this args
  | .bound g t as => w.call g t (as ++ args)
  | .settler id isResolve =>
    unless (← w.promises.get)[id]!.isDecided do
      w.promises.modify fun ps => ps.modify id fun p => { p with isDecided := true }
      if isResolve then
        if let some other ← r.promise? (arg args 0) then if other == id then unknown "a promise of itself"
        r.resolveWith id (arg args 0)
      else r.settle id .rejected (arg args 0)
    return .undef
  | _ => r.typeError

/-- `new f(args)`, with `target` for `new.target`. -/
partial def World.construct (w : World σ) (f : Value) (args : Array Value) (target : Value) : M σ Value := do
  let r := w.with_ w.call w.construct
  let .obj i := f | r.typeError
  match (← r.obj i).kind with
  | .func c =>
    r.burn
    unless c.isConstructor do r.typeError
    let code := (← w.codes.get)[c.code]!
    if c.isDerived then w.deeper (code.run c.env .none f target args)
    else
      let proto := match ← r.getName target "prototype" with | .obj p => p | _ => Known.objectProto.at
      let this ← r.alloc { proto := some proto }
      w.makeFields c this f
      match ← w.deeper (code.run c.env this f target args) with
      | .obj j => return .obj j
      | _ => return this
  | .native id =>
    r.burn
    r.spend (← costOfNative w.toState id .undef args)
    let some make := natives[id]!.make | r.typeError
    let v ← make σ r .undef args
    if !strictEq f target then
      if let (.obj j, .obj p) := (v, ← r.getName target "prototype") then r.heap.modify fun h => h.modify j fun o => { o with proto := some p }
    return v
  | .bound g _ as => w.construct g (as ++ args) (if strictEq f target then g else target)
  | _ => r.typeError

/-- The fields that a class gives to a new object. -/
partial def World.makeFields (w : World σ) (c : Closure) (this f : Value) : M σ Unit := do
  if let some id := c.fields then discard ((← w.codes.get)[id]!.run c.env this f .undef #[])

end

def World.rt (w : World σ) : Rt σ := w.with_ w.call w.construct

/-- What is known where a piece of a script stands. Each scope has a frame when it runs. -/
structure Scope where
  slots : Std.HashMap String Nat := {}
  consts : NameSet := {}
  /-- Names that have no value until they are declared: those of `let`, `const` and `class`. -/
  lexicals : NameSet := {}
  /-- It is a function with *this*, whose frame starts with *this*, the function, `new.target` and `arguments`. -/
  isFunction : Bool := false
  size : Nat := 0
  /-- It is a function, or the script. -/
  isCall : Bool := false
  isScript : Bool := false

structure Place (σ : Type) where
  world : World σ
  globals : Std.HashMap String Value
  scopes : List Scope := []
  strict : Bool := false
  /-- A function in which `super()` makes *this*. -/
  isDerived : Bool := false
  /-- The global object, for a script that asks for it. Then the variables of the script are properties of that. -/
  global : Option Nat := none

namespace Place

def find? (p : Place σ) (x : String) : Option (Nat × Nat × Bool) := go p.scopes 0
where
  go : List Scope → Nat → Option (Nat × Nat × Bool)
    | [], _ => none
    | s :: ss, d => match s.slots[x]? with
      | some i => some (d, i, s.consts.contains x)
      | none => go ss (d + 1)

/-- How far out the function is whose *this* counts here. -/
def functionAt (p : Place σ) : Option Nat := p.scopes.findIdx? (·.isFunction)

/-- Whether a name has no value until it is declared. -/
def isLexical (p : Place σ) (x : String) : Bool := ((p.scopes.find? fun s => s.slots.contains x).map fun s => s.lexicals.contains x).getD false

def enter (p : Place σ) (names : List String) (consts : List String := []) (isFunction : Bool := false) (lexicals : List String := []) : Place σ :=
  let first := if isFunction then 4 else 0
  let (slots, n) := names.foldl (fun (m, n) x => if m.contains x then (m, n) else (m.insert x n, n + 1)) (({} : Std.HashMap String Nat), first)
  { p with scopes := { slots, consts := .ofList consts, lexicals := .ofList lexicals, isFunction, size := n } :: p.scopes }

/-- The same place, whose innermost scope is that of a function, or of the script. -/
def asCall (p : Place σ) (isScript : Bool := false) : Place σ := { p with scopes := match p.scopes with | s :: ss => { s with isCall := !isScript, isScript } :: ss | [] => [] }

/-- What it costs to read a variable, and to give it a value, where that is a property of the global object, one of the script, or one of a function or a block. A
function has two environments. -/
def priceOf (p : Place σ) (x : String) (global script inside : Nat) : Nat := go p.scopes (c.letter * moreLetters x)
where
  c := p.world.prices
  go : List Scope → Nat → Nat
    | [], n => n + global
    | s :: ss, n => if s.slots.contains x then n + (if !s.isScript then inside else if s.lexicals.contains x then script else global) else go ss (n + if s.isCall then 2 * c.environment else c.environment)

def costToRead (p : Place σ) (x : String) : Nat := p.priceOf x 300 p.world.prices.readOfScript p.world.prices.read
def costToWrite (p : Place σ) (x : String) : Nat := p.priceOf x 410 p.world.prices.assignOfScript p.world.prices.assign

/-- What an expression costs without its parts. -/
def costOf (p : Place σ) (e : Expr) : Nat := match e with
  | .name x => p.costToRead x
  | .update _ _ (.name x) => (p.costToRead x + p.costToWrite x) * 3 / 4
  | .assign none (.target (.name x)) _ => p.costToWrite x
  | .assign (some op) (.target (.name x)) _ => (p.costToRead x + p.costToWrite x + costOfBinary op) * 3 / 4
  | e => costOfExpr p.world.prices e

/-- The place of a variable that no declaration makes. It gets one where its name is met first, without a value. -/
def loose (p : Place σ) (x : String) : M σ Nat := do
  match (← p.world.loose.get).idxOf? x with
  | some i => return i
  | none =>
    p.world.frames.modify fun fs => fs.modify 0 (·.push .none)
    p.world.loose.modifyGet fun xs => (xs.size, xs.push x)

/-- Somebody needs a variable that no declaration makes, and it isn't there yet. A page stops there. The run goes on as if it was declared, so that the search knows which
ones have to be. -/
def noteEarly (p : Place σ) (x : String) : M σ Unit := p.world.early.modify fun xs => if xs.contains x then xs else xs.push x

/-- How the value of a name is read that no scope has. -/
def reader (p : Place σ) (x : String) : M σ (M σ Value) := do
  match p.global, p.globals[x]? with
  | some o, _ => return do
    match ← p.world.rt.getOwn o (.str x) with
    | some q => p.world.rt.valueOfProperty (.obj o) q
    | none => unknown s!"the global {x}"
  | none, some v => return do return v
  | none, none =>
    if namesOfThePage.contains x then return unknown s!"the global {x}"
    let i ← p.loose x
    return do
      match (← p.world.frames.get)[0]![i]! with
      | .none => do p.noteEarly x; return .undef
      | v => return v

/-- How such a name gets a value. In strict code there has to be one already. -/
def writer (p : Place σ) (x : String) : M σ (Value → M σ Unit) := do
  match p.global with
  | some o => return fun v => do
    if p.strict && (← p.world.rt.getOwn o (.str x)).isNone then unknown s!"the global {x}"
    p.world.rt.set (.obj o) (.str x) v p.strict
  | none =>
    if p.globals.contains x || namesOfThePage.contains x then return fun _ => unknown s!"the global {x}"
    let i ← p.loose x
    return fun v => do
      if p.strict then if let .none := (← p.world.frames.get)[0]![i]! then p.noteEarly x
      p.world.frames.modify fun fs => fs.modify 0 fun f => f.set! i v

end Place

def frameOf : Env → Nat → Nat
  | [], _ => 0
  | f :: _, 0 => f
  | _ :: env, d + 1 => frameOf env d

namespace World
variable (w : World σ)

def read (env : Env) (d i : Nat) : M σ Value := do
  let fs ← w.frames.get
  return fs[frameOf env d]![i]!

def write (env : Env) (d i : Nat) (v : Value) : M σ Unit := w.frames.modify fun fs => fs.modify (frameOf env d) fun f => f.set! i v

def push (frame : Array Value) : M σ Nat := w.frames.modifyGet fun fs => (fs.size, fs.push frame)

/-- What is being compiled costs so much. -/
def costs (n : Nat) : M σ Unit := w.cost.modify (· + n)

/-- Compiles a part that doesn't run each time. It costs something when it does: `percent` of what it says, and `more`. -/
def counted {α : Type} (compile : M σ (Env → M σ α)) (more : Nat := 0) (percent : Nat := 100) : M σ (Env → M σ α) := do
  let before ← w.cost.swap 0
  let code ← compile
  let n := (← w.cost.swap before) * percent / 100 + more
  return if n == 0 then code else fun env => do w.work.modify (· + n); code env

def addCode (c : FuncCode σ) : M σ Nat := w.codes.modifyGet fun cs => (cs.size, cs.push c)

end World

/-- Whether statements begin with "use strict". -/
def isStrict (ss : List Stmt) : Bool := ss.any fun | .directive t => (t.drop 1).dropLast == Source.ofString "use strict" | _ => false

/-- How many parameters a function has, as its `length` says it: those before the first one with a default. -/
def lengthOf (f : Func) : Nat := (f.params.takeWhile (· matches .slot _ none)).length

/-- What a function is called that is the value of a variable, or of a property. `none` where that is computed. -/
def nameOfTarget : Expr → Option String
  | .name x => some x
  | _ => some ""

def nameOfKey (k : Facts.Syntax.Key) (kind : MethodKind) : Option String := match k with
  | .name x => some (match kind with | .get => "get " ++ x | .set => "set " ++ x | _ => x)
  | _ => none

/-- No script declares a name twice, when one of these is `let`, `const` or `class`. -/
def mustBeDeclaredOnce (others lexicals : List String) : M σ Unit := do
  if lexicals.any others.contains || lexicals.eraseDups.length != lexicals.length then unknown "a name that is declared twice"

def constsOf (ss : List Stmt) : List String := ss.flatMap fun
  | .decl .const ds => slotNames ds
  | _ => []

mutual
/-- Whether there is a function or a class somewhere inside. -/
partial def functionVisit (_ : Unit) : Visit (StateM Bool) where
  expr e := do functionExpr e; return e
  stmt s := do functionStmt s; return s
  stmts ss := do ss.forM functionStmt; return ss
  target e := do functionExpr e; return e
partial def functionExpr (e : Expr) : StateM Bool Unit := do
  match e with
  | .func _ | .class_ _ => set true
  | .object ps => if ps.any (· matches .method ..) then set true else discard ((functionVisit ()).inExpr e)
  | e => unless ← get do discard ((functionVisit ()).inExpr e)
partial def functionStmt (s : Stmt) : StateM Bool Unit := do
  match s with
  | .func _ | .class_ _ => set true
  | s => unless ← get do discard ((functionVisit ()).inStmt s)
end

/-- Names that are read from outside a frame: whether the loop around needs a new frame in each round. -/
def hasFunction (ss : List Stmt) : Bool := ((ss.forM functionStmt).run false).2

mutual
/-- Whether a part of a function can stop there and go on later: it has a `yield` or an `await` of that function. -/
partial def pauseVisit (_ : Unit) : Visit (StateM Bool) where
  expr e := do pauseExpr e; return e
  stmt s := do pauseStmt s; return s
  stmts ss := do ss.forM pauseStmt; return ss
  target e := do pauseExpr e; return e
partial def pauseExpr (e : Expr) : StateM Bool Unit := do
  match e with
  | .yield _ | .yieldAll _ | .await _ => set true
  | .func _ => pure ()
  | .class_ c => c.extends_.forM pauseExpr
  | .object ps =>
    for p in ps do
      match p with
      | .value k e => discard ((pauseVisit ()).key k); pauseExpr e
      | .method k _ _ => discard ((pauseVisit ()).key k)
      | .spread e => pauseExpr e
  | e => unless ← get do discard ((pauseVisit ()).inExpr e)
partial def pauseStmt (s : Stmt) : StateM Bool Unit := do
  match s with
  | .func _ | .class_ _ => pure ()
  | .forOf true .. => set true
  | s => unless ← get do discard ((pauseVisit ()).inStmt s)
end

def pauses (e : Expr) : Bool := ((pauseExpr e).run false).2
def pausesIn (ss : List Stmt) : Bool := ((ss.forM pauseStmt).run false).2

/-- Where a part of a generator or of an async function goes on. -/
structure Control (σ : Type) where
  /-- The generator, or none in an async function. -/
  generator : Option Nat
  throw_ : Value → M σ Pause
  /-- What `return` of a generator does where it waits. -/
  return_ : Value → M σ Pause

/-- A part that can stop: it gets what comes after it. -/
abbrev Steps (σ α : Type) := Control σ → Env → (α → M σ Pause) → M σ Pause

instance {σ α : Type} : Inhabited (Steps σ α) := ⟨fun _ _ _ => return .finished .undef⟩

namespace World
variable (w : World σ)

/-- Something that doesn't stop, and then the rest. -/
def direct {α : Type} (c : Control σ) (act : M σ α) (k : α → M σ Pause) : M σ Pause := do
  match ← w.caught act with
  | .ok a => k a
  | .error v => c.throw_ v

/-- One more round without a stop. -/
def round : M σ Unit := do
  w.rt.burn
  let d ← w.depth.get
  if d ≥ deepest then unknown "many rounds without a stop"
  w.depth.set (d + 1)

/-- `yield`. -/
def pause (c : Control σ) (v : Value) (k : Value → M σ Pause) : M σ Pause := do
  let some g := c.generator | unknown "yield in an async function"
  w.generators.modify fun gs => gs.modify g fun (phase, _) => (phase, fun
    | .next v => k v
    | .throw_ v => c.throw_ v
    | .return_ v => c.return_ v)
  return .yielded v

/-- `yield*`. -/
partial def pauseAll (c : Control σ) (it : Rt.Iterator) (k : Value → M σ Pause) : M σ Pause := do
  w.round
  let inner : Control σ := { c with throw_ := fun _ => unknown "throw into yield*", return_ := fun v => do w.rt.close it; c.return_ v }
  match it with
  | .generator g => w.direct c (w.rt.resume g (.next .undef)) fun
    | .yielded v => w.pause inner v fun _ => pauseAll c it k
    | .finished v => k v
  | it => w.direct c (w.rt.nextOf it) fun
    | some v => w.pause inner v fun _ => pauseAll c it k
    | none => k .undef

/-- `await`. -/
def wait (c : Control σ) (v : Value) (k : Value → M σ Pause) : M σ Pause :=
  w.direct c (w.rt.promiseFor v) fun (id, _) => do
    w.rt.subscribe id (fun v => discard (k v)) (fun v => discard (c.throw_ v))
    return .finished .undef

end World

/-- The parts of an expression that are evaluated before it, and the expression with the names `%0`, `%1`, … in their places. -/
def spilled (e : Expr) : Option (Expr × Array Expr) :=
  let isPlain : Expr → Bool
    | .num _ | .str _ | .bool _ | .null | .super | .«import» | .this => true
    | _ => false
  let put (e : Expr) : StateM (Array Expr) Expr := do if isPlain e then return e else modifyGet fun es => (.name s!"%{es.size}", es.push e)
  let v : Visit (StateM (Array Expr)) := { expr := put, stmt := pure, stmts := pure, target := pure }
  let v : Visit (StateM (Array Expr)) := { v with target := fun e => match e with | .name _ => pure e | e => v.inExpr e }
  match e with
  | .class_ _ | .chain _ | .tagged .. => none
  | .object ps => if ps.any (· matches .method ..) then none else some ((v.inExpr e).run #[])
  | .call (.member o opt k) opt' as => some ((do return .call (.member (← put o) opt (← v.key k)) opt' (← each v.item as) : StateM (Array Expr) Expr).run #[])
  | e => some ((v.inExpr e).run #[])

/-- A step of a chain with `?.` that found nothing has the value `none`. -/
def isSkipped : Value → Bool
  | .none => true
  | _ => false

mutual

partial def expr (p : Place σ) (e : Expr) : M σ (Code σ) := do
  let w := p.world
  let r := w.rt
  w.costs (p.costOf e)
  match e with
  | .name x => match p.find? x with
    | some (d, i, _) => return fun env => do
      match ← w.read env d i with
      | .none => r.fail .referenceErrorProto
      | v => return v
    | none =>
      let read ← p.reader x
      return fun _ => read
  | .this => match p.functionAt with
    | some d =>
      let strict := p.strict
      return fun env => do
        match ← w.read env d 0 with
        | .none => r.fail .referenceErrorProto
        | .obj i => return .obj i
        | v => if strict then return v else match v, p.global with
          | .undef, some o | .null, some o => return .obj o
          | _, _ => unknown "this outside of a method"
    | none => match p.global with
      | some o => return fun _ => return .obj o
      | none => return fun _ => unknown "the global object"
  | .null => return fun _ => return .null
  | .bool b => return fun _ => return .bool b
  | .num x => return fun _ => return .num x
  | .big n => return fun _ => return .big n
  | .str s =>
    let s := Source.toText s
    return fun _ => return .str s
  | .regex text =>
    let (flags, source) := (Source.toText text).toList.reverse.span (· != '/')
    return fun _ => regexp r (.ofList (source.drop 1).reverse.tail) (.ofList flags.reverse)
  | .template ts es =>
    let ts := ts.map Source.toText
    let es ← es.mapM (expr p)
    let first := ts.headD ""
    let rest := es.zip ts.tail
    return fun env => do
      let mut out := first
      for (e, t) in rest do
        let s ← r.toStr (← e env)
        r.burnCopy s.utf8ByteSize
        out := out ++ s ++ t
      return .str out
  | .tagged f ts es =>
    let es ← es.mapM (expr p)
    let raws := ts.toArray.map fun t => Value.str (Source.toText t)
    let values ← ts.toArray.mapM fun t => match unescaped true t with
      | some t => pure (Value.str (Source.toText t))
      | none => pure .undef
    let f ← callee p f
    return fun env => do
      let (f, this) ← f env
      let o ← r.array values
      if let .obj i := o then discard (r.define i (.str "raw") { value := ← r.array raws, enumerable := false })
      let mut args := #[o]
      for e in es do args := args.push (← e env)
      w.call f this args
  | .array is =>
    let is ← items p is
    return fun env => do r.array (← is env)
  | .object ps => object p ps
  | .func f => do
    let (q, x?) := match f.name with
      | some x => (p.enter [x], some x)
      | none => (p, none)
    let make ← closure q f
    match x? with
    | none => return fun env => make env .undef
    | some _ => return fun env => do
      let env := (← w.push #[.none]) :: env
      let v ← make env .undef
      w.write env 0 0 v
      return v
  | .class_ c => class_ p c
  | .unary op e => unary p op e
  | .update prefixed up t =>
    let d : Float := if up then 1 else -1
    let step (v : Value) : M σ (Value × Value) := do
      match v with
      | .num x => return (v, .num (x + d))
      | _ => match ← r.toNumeric v with
        | .num x => return (.num x, .num (x + d))
        | .big n => return (.big n, .big (if up then n + 1 else n - 1))
        | _ => r.typeError
    match t with
    | .name x => match p.find? x with
      | some (d, i, isConst) =>
        return fun env => do
          let v ← w.read env d i
          if let .none := v then r.fail .referenceErrorProto
          let (old, new) ← step v
          if isConst then r.typeError
          w.write env d i new
          return if prefixed then new else old
      | none =>
        let read ← p.reader x
        let write ← p.writer x
        return fun _ => do
          let (old, new) ← step (← read)
          write new
          return if prefixed then new else old
    | t =>
      let place ← place p t
      let strict := p.strict
      return fun env => do
        let (o, k) ← place env
        let (old, new) ← step (← r.get o k)
        r.set o k new strict
        return if prefixed then new else old
  | .binary op a b => binary p op a b
  | .hasPrivate x e =>
    let e ← expr p e
    return fun env => do
      let .obj i ← e env | r.typeError
      return .bool (← r.getOwn i (.str ("\x00" ++ x))).isSome
  | .assign none (.target (.name x)) v =>
    let v ← namedExpr p (some x) v
    match p.find? x with
    | some (d, i, isConst) =>
      let isLexical := p.isLexical x
      return fun env => do
        let v ← v env
        if isLexical then if let .none := ← w.read env d i then r.fail .referenceErrorProto
        if isConst then r.typeError
        w.write env d i v
        return v
    | none =>
      let write ← p.writer x
      return fun env => do
        let v ← v env
        write v
        return v
  | .assign none (.target t) v =>
    let place ← place p t
    let v ← expr p v
    let strict := p.strict
    return fun env => do
      let (o, k) ← place env
      let v ← v env
      r.set o k v strict
      return v
  | .assign none t v =>
    let v ← expr p v
    let t ← pattern p t
    return fun env => do
      let v ← v env
      t env v
      return v
  | .assign (some op) (.target t) v =>
    let v ← if op == .and || op == .or || op == .coalesce then w.counted (namedExpr p (nameOfTarget t) v) else expr p v
    -- `&&=` and the like assign only when they have to.
    let next (old : Value) (env : Env) : M σ (Option Value) := do
      match op with
      | .and => if truthy old then some <$> v env else return none
      | .or => if truthy old then return none else some <$> v env
      | .coalesce => match old with
        | .undef | .null => some <$> v env
        | _ => return none
      | .add => some <$> do r.add old (← v env)
      | op => some <$> do r.arith op old (← v env)
    match t with
    | .name x => match p.find? x with
      | some (d, i, isConst) => return fun env => do
        let old ← w.read env d i
        if let .none := old then r.fail .referenceErrorProto
        match ← next old env with
        | some v =>
          if isConst then r.typeError
          w.write env d i v
          return v
        | none => return old
      | none =>
        let read ← p.reader x
        let write ← p.writer x
        return fun env => do
          let old ← read
          match ← next old env with
          | some v => write v; return v
          | none => return old
    | t =>
      let place ← place p t
      let strict := p.strict
      return fun env => do
        let (o, k) ← place env
        let old ← r.get o k
        match ← next old env with
        | some v => r.set o k v strict; return v
        | none => return old
  | .assign (some _) _ _ => return fun _ => unknown "an assignment to a pattern"
  | .cond c a b =>
    let c ← condition p c
    let a ← w.counted (expr p a)
    let b ← w.counted (expr p b)
    return fun env => do if ← c env then a env else b env
  | .seq [e] => expr p e
  | .seq es =>
    let es ← es.mapM (expr p)
    match es.reverse with
    | [] => return fun _ => return .undef
    | last :: before =>
      let before := before.reverse
      return fun env => do
        for e in before do discard (e env)
        last env
  | .member .super _ k =>
    let k ← key p k
    let some d := p.functionAt | return fun _ => unknown "super"
    return fun env => do
      let this ← w.read env d 0
      let some i ← home w env d | return .undef
      let k ← k env
      match ← r.lookup i k with
      | some q => r.valueOfProperty this q
      | none => return .undef
  | .member o opt (.name "length") =>
    let o ← expr p o
    return fun env => do
      match ← o env with
      | .str s => r.spend w.prices.textLength; return .num (sizeOfText s).toFloat
      | .none => return .none
      | v =>
        if opt then
          if isNullish v then return .none
        if let some es ← r.elements? v then return .num es.size.toFloat
        r.get v (.str "length")
  | .member o opt (.computed k) =>
    let o ← expr p o
    let k ← expr p k
    return fun env => do
      let o ← o env
      match o with
      | .none => return .none
      | .undef | .null => if opt then return .none else discard (k env); r.typeError
      | o =>
        let k ← k env
        match k, o with
        | .num x, .obj i =>
          if let .array es := (← w.heap.get)[i]!.kind then
            if x ≥ 0 && x < es.size.toFloat && x == x.floor then
              match es[x.toUInt64.toNat]! with
              | .none => return .undef
              | v => return v
          r.get o (← r.toKey k)
        | _, _ =>
          if o matches .str _ then r.spend (w.prices.ofText + 200)
          r.get o (← r.toKey k)
  | .member o opt k =>
    let o ← expr p o
    let k ← key p k
    return fun env => do
      match ← o env with
      | .none => return .none
      | .undef => if opt then return .none else r.typeError
      | .null => if opt then return .none else r.typeError
      | o => r.get o (← k env)
  | .call .super _ as =>
    let as ← items p as
    let some d := p.functionAt | return fun _ => unknown "super"
    return fun env => do
      let f ← w.read env d 1
      let target ← w.read env d 2
      let .obj i := f | unknown "super"
      let some parent := (← r.obj i).proto | r.typeError
      let args ← as env
      let this ← w.construct (.obj parent) args target
      unless isSkipped (← w.read env d 0) do r.fail .referenceErrorProto
      w.write env d 0 this
      if let .func c := (← r.obj i).kind then w.makeFields c this f
      return this
  | .call (.«import») _ _ => return fun _ => unknown "import"
  | .call f opt as =>
    let f ← callee p f
    let as ← items p as
    return fun env => do
      let (f, this) ← f env
      match f with
      | .none => return .none
      | .undef | .null => if opt then return .none else discard (as env); r.typeError
      | f => w.call f this (← as env)
  | .new f as =>
    let f ← expr p f
    let as ← items p as
    return fun env => do
      let f ← f env
      w.construct f (← as env) f
  | .chain e =>
    let e ← expr p e
    return fun env => do
      match ← e env with
      | .none => return .undef
      | v => return v
  | .newTarget => match p.functionAt with
    | some d => return fun env => w.read env d 2
    | none => return fun _ => unknown "new.target"
  | .yield _ | .yieldAll _ | .await _ => return fun _ => unknown "a generator"
  | .importMeta | .super | .import => return fun _ => unknown "a module"

/-- The object in whose prototype `super` looks. -/
partial def home (w : World σ) (env : Env) (d : Nat) : M σ (Option Nat) := do
  let .obj i ← w.read env d 1 | return none
  let .func c := (← w.rt.obj i).kind | return none
  let .obj h := c.home | return none
  return (← w.rt.obj h).proto

/-- A condition: whether the value counts as true. -/
partial def condition (p : Place σ) (e : Expr) : M σ (Env → M σ Bool) := do
  match e with
  | .unary .not e =>
    let c ← condition p e
    return fun env => return !(← c env)
  | .binary .lt a b =>
    p.world.costs (costOfBinary .lt)
    let a ← expr p a
    let b ← expr p b
    let r := p.world.rt
    return fun env => do
      let x ← a env
      let y ← b env
      match x, y with
      | .num x, .num y => return x < y
      | x, y => return (← r.less x y) == some true
  | e =>
    let c ← expr p e
    return fun env => return truthy (← c env)

/-- What is called, and its *this*. -/
partial def callee (p : Place σ) (e : Expr) : M σ (Env → M σ (Value × Value)) := do
  let w := p.world
  let r := w.rt
  match e with
  | .member .super _ _ =>
    let f ← expr p e
    let some d := p.functionAt | return fun _ => unknown "super"
    return fun env => return (← f env, ← w.read env d 0)
  | .member o opt k =>
    w.costs (costOfExpr w.prices e)
    let o ← expr p o
    let k ← key p k
    return fun env => do
      match ← o env with
      | .none => return (.none, .undef)
      | .undef => if opt then return (.none, .undef) else r.typeError
      | .null => if opt then return (.none, .undef) else r.typeError
      | o =>
        if o matches .str _ | .num _ then r.spend w.prices.ofText
        return (← r.get o (← k env), o)
  | .chain (.member o opt k) =>
    let f ← callee p (.member o opt k)
    return fun env => do
      match ← f env with
      | (.none, _) => return (.undef, .undef)
      | v => return v
  | .seq [.member o opt k] => callee p (.member o opt k)
  | .name "eval" => match p.find? "eval" with
    | some _ => plain
    | none => return fun _ => unknown "eval"
  | _ => plain
where
  plain : M σ (Env → M σ (Value × Value)) := do
    let f ← expr p e
    return fun env => return (← f env, .undef)

partial def key (p : Place σ) (k : Facts.Syntax.Key) : M σ (Env → M σ Quick.Key) := do
  match k with
  | .name x => return fun _ => return .str x
  | .computed e =>
    let e ← expr p e
    return fun env => do p.world.rt.toKey (← e env)
  | .hidden x => return fun _ => return .str ("\x00" ++ x)

/-- The object and the key of a place. -/
partial def place (p : Place σ) (t : Expr) : M σ (Env → M σ (Value × Quick.Key)) := do
  match t with
  | .member .super _ _ => return fun _ => unknown "an assignment to super"
  | .member o _ k =>
    let o ← expr p o
    let r := p.world.rt
    match k with
    | .hidden x => return fun env => do
      let v ← o env
      let .obj i := v | r.typeError
      -- A private field has to be there.
      unless (← r.getOwn i (.str ("\x00" ++ x))).isSome do
        unless (← r.lookup i (.str ("\x00" ++ x))).isSome do r.typeError
      return (v, .str ("\x00" ++ x))
    | k =>
      let k ← key p k
      return fun env => do
        let o ← o env
        let k ← k env
        if isNullish o then r.typeError
        return (o, k)
  | _ => return fun _ => unknown "an assignment to something else"

partial def items (p : Place σ) (is : List Item) : M σ (Env → M σ (Array Value)) := do
  let r := p.world.rt
  match is with
  | [] => return fun _ => return #[]
  | [.expr a] =>
    let a ← expr p a
    return fun env => return #[← a env]
  | [.expr a, .expr b] =>
    let a ← expr p a
    let b ← expr p b
    return fun env => return #[← a env, ← b env]
  | is =>
    let is ← is.mapM fun
      | .hole => pure (fun (_ : Env) (out : Array Value) => (return out.push .none : M σ (Array Value)))
      | .expr e => do
        let e ← expr p e
        pure fun env out => return out.push (← e env)
      | .spread e => do
        let e ← expr p e
        pure fun env out => return out ++ (← r.listOf (← e env))
    return fun env => do
      let mut out := #[]
      for i in is do out ← i env out
      return out

partial def object (p : Place σ) (ps : List Facts.Syntax.Property) : M σ (Code σ) := do
  let w := p.world
  let r := w.rt
  let isPlain := ps.all fun | .value (.name x) _ => x != "__proto__" && (indexOfName x).isNone | _ => false
  if isPlain then
    let es ← ps.mapM fun
      | .value (.name x) e => do return (Quick.Key.str x, ← namedExpr p (some x) e)
      | _ => do return (.str "", fun _ => return .undef)
    return fun env => do
      let mut t : Table := {}
      for (k, e) in es do t := t.set k { value := ← e env }
      r.alloc { proto := some Known.objectProto.at, props := t }
  let ps ← ps.mapM fun
    | .value (.name "__proto__") e => do
      let e ← expr p e
      pure fun (env : Env) (i : Nat) => do
        match ← e env with
        | .obj j => r.heap.modify fun h => h.modify i fun o => { o with proto := some j }
        | .null => r.heap.modify fun h => h.modify i fun o => { o with proto := none }
        | _ => pure ()
    | .value k e => do
      let name := nameOfKey k .method
      let k ← key p k
      let e ← namedExpr p name e
      pure fun env i => do
        let k ← k env
        discard (r.define i k { value := ← e env })
    | .method k kind f => do
      let name := nameOfKey k kind
      let k ← key p k
      let f ← closure p f true name
      pure fun env i => do
        let k ← k env
        addMethod r i k kind (← f env (.obj i)) true
    | .spread e => do
      let e ← expr p e
      pure fun env i => do
        let v ← e env
        if isNullish v then return
        for x in ← r.enumerableNames v do
          r.spend 70
          discard (r.define i (.str x) { value := ← r.getName v x })
  return fun env => do
    let o ← r.object []
    let .obj i := o | return o
    for q in ps do q env i
    return o

partial def addMethod (r : Rt σ) (i : Nat) (k : Quick.Key) (kind : MethodKind) (f : Value) (enumerable : Bool) : M σ Unit := do
  match kind with
  | .method => discard (r.define i k { value := f, enumerable })
  | kind =>
    let old := ((← r.obj i).props.get? k).filter (·.isAccessor)
    let old := old.getD { isAccessor := true, enumerable }
    discard (r.define i k (if kind == .get then { old with value := f } else { old with setter := f }))

partial def unary (p : Place σ) (op : UnaryOp) (e : Expr) : M σ (Code σ) := do
  let r := p.world.rt
  match op, e with
  | .typeof, .name x =>
    let e ← expr p e
    return fun env => do let v ← e env; return .str (typeName (← r.isCallable v) v)
  | .delete, .member o _ k =>
    let o ← expr p o
    let k ← key p k
    let strict := p.strict
    return fun env => do
      let o ← o env
      let k ← k env
      let .obj i := o | return .bool true
      let some q ← r.askOwn i k | return .bool true
      unless q.configurable do if strict then r.typeError else return .bool false
      if let .func _ := (← r.obj i).kind then if k == .str "name" || k == .str "length" then unknown "a function without its name"
      r.heap.modify fun h => h.modify i fun o =>
        match o.kind, k with
        | .array es, .str s => match indexOfName s with
          | some n => { o with kind := .array (es.set! n .none) }
          | none => { o with props := o.props.erase k }
        | _, _ => { o with props := o.props.erase k }
      return .bool true
  | .delete, _ => return fun _ => unknown "delete"
  | op, e =>
    let e ← expr p e
    match op with
    | .not => return fun env => return .bool !(truthy (← e env))
    | .void => return fun env => do discard (e env); return .undef
    | .typeof => return fun env => do let v ← e env; return .str (typeName (← r.isCallable v) v)
    | .plus => return fun env => do return .num (← r.toNumber (← e env))
    | .minus => return fun env => do
      match ← r.toNumeric (← e env) with
      | .num x => return .num (-x)
      | .big n => return .big (-n)
      | _ => r.typeError
    | _ => return fun env => do
      match ← r.toNumeric (← e env) with
      | .num x => return .num (ofInt32 (~~~ toUint32 x))
      | .big n => return .big (-n - 1)
      | _ => r.typeError

partial def binary (p : Place σ) (op : BinaryOp) (a b : Expr) : M σ (Code σ) := do
  let r := p.world.rt
  let a ← expr p a
  let b ← if op == .and || op == .or || op == .coalesce then p.world.counted (expr p b) else expr p b
  let both (f : Value → Value → M σ Value) : Code σ := fun env => do
    let x ← a env
    let y ← b env
    f x y
  let numbers (f : Float → Float → Float) : Code σ := both fun x y => match x, y with
    | .num x, .num y => return .num (f x y)
    | x, y => r.arith op x y
  let compare (f : Float → Float → Bool) (swap negated : Bool) : Code σ := both fun x y => match x, y with
    | .num x, .num y => return .bool (f x y)
    | x, y => do
      -- `a>b` is `b<a`, and `a<=b` is not `b<a`, but for NaN.
      match ← if swap then r.less y x else r.less x y with
      | none => return .bool false
      | some v => return .bool (v != negated)
  return match op with
  | .add => both fun x y => match x, y with
    | .num x, .num y => return .num (x + y)
    | x, y => r.add x y
  | .sub => numbers (· - ·)
  | .mul => numbers (· * ·)
  | .div => numbers (· / ·)
  | .rem => numbers remainder
  | .lt => compare (fun x y => x < y) false false
  | .gt => compare (fun x y => x > y) true false
  | .le => compare (fun x y => x ≤ y) true true
  | .ge => compare (fun x y => x ≥ y) false true
  | .same => both fun x y => return .bool (strictEq x y)
  | .notSame => both fun x y => return .bool !(strictEq x y)
  | .eq => both fun x y => return .bool (← r.looseEq x y)
  | .ne => both fun x y => return .bool !(← r.looseEq x y)
  | .and => fun env => do let x ← a env; if truthy x then b env else return x
  | .or => fun env => do let x ← a env; if truthy x then return x else b env
  | .coalesce => fun env => do match ← a env with
    | .undef | .null => b env
    | x => return x
  | .instanceOf => both fun x y => return .bool (← r.instanceOf x y)
  | .isIn => both fun x y => do
    let .obj i := y | r.typeError
    return .bool (← r.lookup i (← r.toKey x)).isSome
  | op => both (r.arith op)

/-- What makes a function of the script, with the object that `super` starts from. A function without a name of its own is called `name`, which comes from where it
stands. -/
partial def closure (p : Place σ) (f : Func) (isMethod : Bool := false) (name : Option String := some "") : M σ (Env → Value → M σ Value) := do
  let w := p.world
  let id ← w.addCode (← function p f false)
  let isConstructor := !f.arrow && !isMethod && !f.async && !f.generator
  let name := f.name.or name
  return fun env home => w.rt.alloc { proto := some Known.functionProto.at, kind := .func { code := id, env, home, isConstructor, name, length := lengthOf f } }

/-- A value for something with a name. A function or a class without one gets that. -/
partial def namedExpr (p : Place σ) (name : Option String) (e : Expr) : M σ (Code σ) := do
  match e with
  | .func f =>
    if f.name.isSome then return ← expr p e
    p.world.costs (p.costOf e)
    let make ← closure p f false name
    return fun env => make env .undef
  | .class_ c =>
    if c.name.isSome then return ← expr p e
    p.world.costs (p.costOf e)
    class_ p c name
  | .seq [e] => namedExpr p name e
  | e => expr p e

/-- The code of a function, which says what a call costs. -/
partial def function (p : Place σ) (f : Func) (isDerived : Bool) : M σ (FuncCode σ) := do
  let w := p.world
  let before ← w.cost.swap 0
  let code ← functionCode p f isDerived
  let inside ← w.cost.swap before
  let params := f.params.length
  let strict := p.strict || isStrict f.body
  -- A function that isn't strict has an object with its arguments, each of which is one with its parameter.
  let isLinked := !f.arrow && !strict && f.rest.isNone && f.params.all (· matches .slot (.target (.name _)) none)
  let c := w.prices
  let (own, missing, extra) := if isLinked then (c.argument, c.missing, 95) else if f.rest.isSome then (345, 130, 229) else (345, 130, if f.arrow then 0 else 60)
  let declared := varNames f.body
  let letters := c.letter * ((declared.map moreLetters).sum + 3 * ((lexicalNames f.body).map moreLetters).sum + 2 * ((slotNames f.params).map moreLetters).sum)
  let fixed := inside + 205 + letters + 33 * declared.length + (if f.arrow then 0 else if strict then c.strictArguments else c.arguments) + (if f.rest.isSome then 350 else 0) + if f.async || f.generator then 900 else 0
  return ⟨fun env this self target args => do
    let given := min args.size params
    w.work.modify (· + (fixed + own * given + missing * (params - given) + extra * (args.size - given) + if given < params then 150 else 0))
    code.run env this self target args⟩

partial def functionCode (p : Place σ) (f : Func) (isDerived : Bool) : M σ (FuncCode σ) := do
  if f.async && f.generator then return ⟨fun _ _ _ _ _ => unknown "an async generator"⟩
  let w := p.world
  let r := w.rt
  let bound := slotNames f.params ++ (f.rest.map patternNames).getD []
  let lexical := lexicalNames f.body
  let strict := p.strict || f.body.any fun | .directive t => t.drop 1 |>.dropLast |> (· == Source.ofString "use strict") | _ => false
  let usesArguments := !f.arrow && looksAtArguments f
  -- Where the code isn't strict, `arguments[0]` and the first parameter are one place. So a parameter that changes would change that, too.
  let isLinked := usesArguments && !strict && f.rest.isNone && f.params.all fun | .slot (.target (.name _)) none => true | _ => false
  let usage := if isLinked then Usage.ofScript f.body else {}
  let changing := if isLinked then (slotNames f.params).zipIdx.filterMap fun (x, i) => if usage.writesOf x + usage.updatesOf x > 0 then some i else none else []
  mustBeDeclaredOnce (bound ++ varNames f.body) lexical
  let names := bound ++ varNames f.body ++ lexical ++ (if usesArguments then ["arguments"] else [])
  let q := { (p.enter names (constsOf f.body) (!f.arrow) lexical).asCall with strict, isDerived }
  let scope := q.scopes.headD {}
  let n := scope.size
  let slot (x : String) : Nat := scope.slots.getD x 0
  -- `let` and `const` have no value until they are declared.
  let frame := lexical.foldl (fun (a : Array Value) x => if bound.contains x then a else a.set! (slot x) .none) (Array.replicate n .undef)
  let simple := f.params.mapM fun | .slot (.target (.name x)) none => some (slot x) | _ => none
  let params : Array (Env → Value → M σ Unit) ← match simple with
    | some _ => pure #[]
    | none => f.params.toArray.mapM (slotCode q)
  let simple := simple.map List.toArray
  let rest ← f.rest.mapM (pattern q)
  let count := f.params.length
  let body := f.body.filter fun | .directive _ => false | _ => true
  let hoisted ← functions q body
  let isArrow := f.arrow
  let argumentsAt := slot "arguments"
  let enter (env : Env) (this self target : Value) (args : Array Value) : M σ Env := do
    let mut fr := frame
    unless isArrow do fr := ((fr.set! 0 this).set! 1 self).set! 2 target
    if let some slots := simple then
      for h : i in [0:slots.size] do
        if h' : i < args.size then fr := fr.set! slots[i] (match args[i] with | .none => .undef | v => v)
    let env := (← w.push fr) :: env
    if changing.any (· < args.size) then unknown "arguments that change with a parameter"
    if usesArguments then
      let ps := args.toList.zipIdx.map fun (v, i) => (Quick.Key.str (toString i), ({ value := v } : Quick.Property))
      let o ← r.alloc { proto := some Known.objectProto.at, props := .ofList (ps ++ [(.str "length", { value := .num args.size.toFloat, enumerable := false }),
        (.sym 0, { value := ← r.get (.obj Known.arrayProto.at) (.sym 0), enumerable := false })]) }
      w.write env 0 argumentsAt o
    for (s, i) in params.zipIdx do s env (arg args i)
    if let some rest := rest then rest env (← r.array (args.extract count args.size))
    for h in hoisted do h env
    return env
  if f.generator then
    let body ← stepsIn q body
    return ⟨fun env this self target args => do
      let env ← enter env this self target args
      let g ← w.generators.modifyGet fun gs => (gs.size, gs.push (.waiting, fun _ => return .finished .undef))
      let c : Control σ := { generator := some g, throw_ := fun v => throw (.thrown v), return_ := fun v => return .finished v }
      w.generators.modify fun gs => gs.set! g (.waiting, fun
        | .next _ => body c env fun | .ret v => return .finished v | _ => return .finished .undef
        | .throw_ v => throw (.thrown v)
        | .return_ v => return .finished v)
      r.alloc { proto := some Known.generatorProto.at, kind := .generator g }⟩
  if f.async then
    let body ← stepsIn q body
    return ⟨fun env this self target args => do
      let (id, promise) ← r.newPromise
      let c : Control σ := { generator := none, throw_ := fun v => do r.settle id .rejected v; return .finished .undef
                             return_ := fun v => do r.resolveWith id v; return .finished .undef }
      match ← w.caught (enter env this self target args) with
      | .error v => r.settle id .rejected v
      | .ok env => discard (body c env fun | .ret v => c.return_ v | _ => c.return_ .undef)
      return promise⟩
  match body with
  | [.return_ (some e)] =>
    let e ← expr q e
    if isDerived then return ⟨fun _ _ _ _ _ => unknown "a strange constructor"⟩
    return ⟨fun env this self target args => do e (← enter env this self target args)⟩
  | body =>
    let body ← statements q body
    return ⟨fun env this self target args => do
      let env ← enter env this self target args
      let v ← match ← body env with
        | .ret v => pure v
        | _ => pure .undef
      if isDerived then
        if let .obj _ := v then return v
        match ← w.read env 0 0 with
        | .none => r.fail .referenceErrorProto
        | v => return v
      return v⟩

/-- An expression that can stop. -/
partial def steps (p : Place σ) (e : Expr) : M σ (Steps σ Value) := do
  let w := p.world
  if !pauses e then
    let e ← expr p e
    return fun c env k => w.direct c (e env) k
  match e with
  | .yield none => return fun c _ k => w.pause c .undef k
  | .yield (some e) =>
    let e ← steps p e
    return fun c env k => e c env fun v => w.pause c v k
  | .yieldAll e =>
    let e ← steps p e
    return fun c env k => e c env fun v => w.direct c (w.rt.iteratorOf v) fun it => w.pauseAll c it k
  | .await e =>
    let e ← steps p e
    return fun c env k => e c env fun v => w.wait c v k
  | .binary op a b =>
    if op == .and || op == .or || op == .coalesce then
      let a ← steps p a
      let b ← steps p b
      return fun c env k => a c env fun v =>
        let goesOn := match op with
          | .and => truthy v
          | .or => !truthy v
          | _ => isNullish v
        if goesOn then b c env k else k v
    else spill p (.binary op a b)
  | .cond t a b =>
    let t ← steps p t
    let a ← steps p a
    let b ← steps p b
    return fun c env k => t c env fun v => if truthy v then a c env k else b c env k
  | .seq es =>
    let es ← es.mapM (steps p)
    return fun c env k =>
      let rec go : List (Steps σ Value) → Value → M σ Pause
        | [], v => k v
        | e :: es, _ => e c env (go es)
      go es .undef
  | e => spill p e

/-- The parts of an expression one after the other, and then the expression with what they gave. -/
partial def spill (p : Place σ) (e : Expr) : M σ (Steps σ Value) := do
  let w := p.world
  let some (e, parts) := spilled e | return fun _ _ _ => unknown "a pause in a strange place"
  let parts ← parts.mapM (steps p)
  let q := p.enter ((List.range parts.size).map fun i => s!"%{i}")
  let e ← expr q e
  return fun c env k => do
    let inner := (← w.push (Array.replicate parts.size .undef)) :: env
    let rec go : List (Steps σ Value × Nat) → M σ Pause
      | [] => w.direct c (e inner) k
      | (a, i) :: rest => a c env fun v => do
        w.write inner 0 i v
        go rest
    go parts.toList.zipIdx

/-- Statements that can stop, with the functions that they declare. -/
partial def stepsIn (p : Place σ) (ss : List Stmt) : M σ (Steps σ Done) := do
  let w := p.world
  if !pausesIn ss then
    let b ← statements p ss
    return fun c env k => w.direct c (b env) k
  let acts ← (ss.filter fun | .func _ | .empty | .directive _ => false | _ => true).mapM (stepsOf p · [])
  return fun c env k =>
    let rec go : List (Steps σ Done) → M σ Pause
      | [] => k .normal
      | a :: as => a c env fun
        | .normal => go as
        | d => k d
    go acts

/-- A block that can stop. -/
partial def stepsBlock (p : Place σ) (ss : List Stmt) : M σ (Steps σ Done) := do
  let names := lexicalNames ss
  mustBeDeclaredOnce [] names
  let q := if names.isEmpty then p else p.enter names (constsOf ss) false names
  let n := (q.scopes.headD {}).size
  let hoisted ← functions q ss
  let b ← stepsIn q ss
  return fun c env k => do
    let env ← if names.isEmpty then pure env else pure ((← p.world.push (Array.replicate n .none)) :: env)
    for h in hoisted do h env
    b c env k

/-- A statement that can stop. -/
partial def stepsOf (p : Place σ) (s : Stmt) (labels : List String) : M σ (Steps σ Done) := do
  let w := p.world
  let r := w.rt
  if !pausesIn [s] then
    let s ← stmt p s labels
    return fun c env k => w.direct c (s env) k
  /- How a round of a loop ends: whether the next one comes. -/
  let after (d : Done) (next : M σ Pause) (k : Done → M σ Pause) : M σ Pause := match d with
    | .normal | .cont none => next
    | .brk none => k .normal
    | .cont (some l) => if labels.contains l then next else k d
    | d => k d
  match s with
  | .expr e =>
    let e ← steps p e
    return fun c env k => e c env fun _ => k .normal
  | .decl kind ds =>
    let ds ← ds.filterMapM fun
      | .slot t (some e) => do
        let t ← pattern p t
        let e ← steps p e
        return some fun (c : Control σ) (env : Env) (k : Unit → M σ Pause) => e c env fun v => w.direct c (t env v) k
      | .slot t none => do
        if kind == .var then return none
        let t ← pattern p t
        return some fun c env k => w.direct c (t env .undef) k
      | .hole => return none
    return fun c env k =>
      let rec go : List (Control σ → Env → (Unit → M σ Pause) → M σ Pause) → M σ Pause
        | [] => k .normal
        | d :: ds => d c env fun _ => go ds
      go ds
  | .return_ (some e) =>
    let e ← steps p e
    return fun c env k => e c env fun v => k (.ret v)
  | .throw e =>
    let e ← steps p e
    return fun c env _ => e c env c.throw_
  | .if_ t a b =>
    let t ← steps p t
    let a ← stepsOf p a []
    let b ← b.mapM (stepsOf p · [])
    return fun c env k => t c env fun v => if truthy v then a c env k else match b with
      | some b => b c env k
      | none => k .normal
  | .block ss => stepsBlock p ss
  | .labelled l s =>
    let s ← stepsOf p s (l :: labels)
    return fun c env k => s c env fun d => match d with
      | .brk (some l') => k (if l == l' then .normal else d)
      | d => k d
  | .while_ t body => stepsOf p (.for_ none (some t) none body) labels
  | .doWhile body t =>
    let body ← stepsOf p body []
    let t ← steps p t
    return fun c env k =>
      let rec again : M σ Pause := do
        w.round
        body c env fun d => after d (t c env fun v => if truthy v then again else k .normal) k
      again
  | .for_ start test step body =>
    let names := match start with
      | some (.decl .let_ ds) | some (.decl .const ds) => slotNames ds
      | _ => []
    let q := if names.isEmpty then p else p.enter names (match start with | some (.decl .const _) => names | _ => []) false names
    let n := (q.scopes.headD {}).size
    let start ← start.mapM (stepsOf q · [])
    let test ← test.mapM (steps q)
    let step ← step.mapM (steps q)
    let body ← stepsOf q body []
    return fun c env k => do
      let first ← if names.isEmpty then pure env else pure ((← w.push (Array.replicate n .none)) :: env)
      let next (env : Env) : M σ Env := do
        match names, env with
        | _ :: _, f :: rest => return (← w.push (← w.frames.get)[f]!) :: rest
        | _, env => return env
      let rec rounds (env : Env) : M σ Pause := do
        w.round
        let run : M σ Pause := body c env fun d => after d (do
          let env ← next env
          match step with
          | some s => s c env fun _ => rounds env
          | none => rounds env) k
        match test with
        | some t => t c env fun v => if truthy v then run else k .normal
        | none => run
      match start with
      | some s => s c first fun _ => rounds first
      | none => rounds first
  | .forOf isAwait start e body =>
    if isAwait then return fun _ _ _ => unknown "for await"
    let (q, bind) ← head p start
    let e ← steps p e
    let body ← stepsOf q body []
    return fun c env k => e c env fun v => w.direct c (r.iteratorOf v) fun it =>
      let c' := { c with return_ := fun v => do r.close it; c.return_ v }
      let rec values (env : Env) : M σ Pause := do
        w.round
        w.direct c (r.nextOf it) fun
          | none => k .normal
          | some v => w.direct c' (bind env v) fun inner => body c' inner fun d => after d (values env) fun d => do
            r.close it
            k d
      values env
  | .forIn start e body =>
    let (q, bind) ← head p start
    let e ← steps p e
    let body ← stepsOf q body []
    return fun c env k => e c env fun v => w.direct c (r.inNames v) fun xs =>
      let rec names : List String → M σ Pause
        | [] => k .normal
        | x :: xs => do
          w.round
          w.direct c (bind env (.str x)) fun inner => body c inner fun d => after d (names xs) k
      names xs.toList
  | .try_ body handler finalizer =>
    let body ← stepsBlock p body
    let handler ← handler.mapM fun h => do
      let names := (h.param.map patternNames).getD []
      let q := if names.isEmpty then p else p.enter names
      let bind ← h.param.mapM (pattern q)
      let n := (q.scopes.headD {}).size
      let b ← stepsBlock q h.body
      pure fun (c : Control σ) (env : Env) (v : Value) (k : Done → M σ Pause) => do
        let env ← if names.isEmpty then pure env else pure ((← w.push (Array.replicate n .undef)) :: env)
        w.direct c (match bind with | some bind => bind env v | none => return ()) fun _ => b c env k
    let finalizer ← finalizer.mapM (stepsBlock p)
    return fun c env k =>
      -- What comes after the statement waits for its `finally`.
      let finish (rest : M σ Pause) : M σ Pause := match finalizer with
        | none => rest
        | some f => f c env fun
          | .normal => rest
          | d => k d
      let outer : Control σ := { c with throw_ := fun v => finish (c.throw_ v), return_ := fun v => finish (c.return_ v) }
      let inner : Control σ := match handler with
        | none => outer
        | some h => { outer with throw_ := fun v => h outer env v fun d => finish (k d) }
      body inner env fun d => finish (k d)
  | .switch e cases =>
    let e ← steps p e
    let all := cases.flatMap (·.body)
    let names := lexicalNames all
    let q := if names.isEmpty then p else p.enter names (constsOf all) false names
    let n := (q.scopes.headD {}).size
    let hoisted ← functions q all
    let tests ← cases.mapM fun c => c.test.mapM (expr q)
    let bodies ← cases.mapM fun c => stepsIn q c.body
    let default := cases.findIdx? (·.test.isNone)
    return fun c env k => e c env fun v => w.direct c (do
      let env ← if names.isEmpty then pure env else pure ((← w.push (Array.replicate n .none)) :: env)
      for h in hoisted do h env
      for (t, i) in tests.zipIdx do
        if let some t := t then if strictEq v (← t env) then return (env, some i)
      return (env, default)) fun (env, start) =>
        let rec cases : List (Steps σ Done) → M σ Pause
          | [] => k .normal
          | b :: bs => b c env fun
            | .normal => cases bs
            | .brk none => k .normal
            | d => k d
        match start with
        | some i => cases (bodies.drop i)
        | none => k .normal
  | _ => return fun _ _ _ => unknown "a pause in a strange place"


/-- The functions that a list of statements declares are made before it runs. -/
partial def functions (p : Place σ) (ss : List Stmt) : M σ (Array (Env → M σ Unit)) := do
  let mut out : Array (Env → M σ Unit) := #[]
  for s in ss do
    if let .func f := s then
      if let some (d, i, _) := f.name.bind p.find? then
        let make ← closure p { f with name := none } false f.name
        let act : Env → M σ Unit := fun env => do p.world.write env d i (← make env .undef)
        out := out.push act
      else if let (some x, some o) := (f.name, p.global) then
        let make ← closure p { f with name := none } false f.name
        out := out.push fun env => do discard (p.world.rt.define o (.str x) { value := ← make env .undef, configurable := false })
  return out

/-- Binds or assigns a value to a pattern. -/
partial def pattern (p : Place σ) (t : Pattern) : M σ (Env → Value → M σ Unit) := do
  let w := p.world
  let r := w.rt
  match t with
  | .target (.name x) =>
    w.costs (p.costToWrite x)
    match p.find? x with
    | some (d, i, _) => return fun env v => w.write env d i v
    | none =>
      let write ← p.writer x
      return fun _ v => write v
  | .target t =>
    let place ← place p t
    let strict := p.strict
    return fun env v => do
      let (o, k) ← place env
      r.set o k v strict
  | .object ps rest =>
    let ps ← ps.mapM fun | .mk k q init => do return (← key p k, ← slotCode p (.slot q init))
    let rest ← rest.mapM (pattern p)
    return fun env v => do
      if isNullish v then r.typeError
      let mut seen : Array Quick.Key := #[]
      for (k, s) in ps do
        let k ← k env
        seen := seen.push k
        s env (← r.get v k)
      if let some rest := rest then
        let o ← r.object []
        if let .obj i := o then
          for x in ← r.enumerableNames v do
            unless seen.contains (.str x) do discard (r.define i (.str x) { value := ← r.getName v x })
        rest env o
  | .array ps rest =>
    let ps ← ps.mapM fun
      | .hole => pure none
      | s => some <$> slotCode p s
    let rest ← rest.mapM (pattern p)
    return fun env v => do
      match ← r.elements? v with
      | some es =>
        for (s, i) in ps.toArray.zipIdx do
          if let some s := s then s env (readAt es i)
        if let some rest := rest then rest env (← r.array (Rt.filled (es.extract ps.length es.size)))
      | none =>
        let it ← r.iteratorOf v
        for s in ps do
          let v := (← r.nextOf it).getD .undef
          if let some s := s then s env v
        if rest.isNone then r.close it
        if let some rest := rest then
          let mut out := #[]
          repeat
            r.burn
            match ← r.nextOf it with
            | some v => out := out.push v
            | none => break
          rest env (← r.array out)

/-- A pattern with its default. -/
partial def slotCode (p : Place σ) (s : Slot) : M σ (Env → Value → M σ Unit) := do
  match s with
  | .hole => return fun _ _ => return ()
  | .slot q none => pattern p q
  | .slot q (some e) =>
    let name := match q with | .target t => nameOfTarget t | _ => some ""
    let q ← pattern p q
    let e ← p.world.counted (namedExpr p name e)
    return fun env v => do
      match v with
      | .undef | .none => q env (← e env)
      | v => q env v

partial def class_ (p : Place σ) (c : Class) (name : Option String := some "") : M σ (Code σ) := do
  let name := c.name.or name
  let hasName := c.elements.any fun | .method true (.name "name") .. | .field true (.name "name") _ => true | _ => false
  let p := { p with strict := true }
  let w := p.world
  let r := w.rt
  let inner := c.name.isSome
  let p := if inner then p.enter c.name.toList else p
  let parent ← c.extends_.mapM (expr p)
  let isDerived := c.extends_.isSome
  let ctor := c.elements.findSome? fun | .method false (.name "constructor") .method f => some f | _ => none
  let code ← match ctor with
    | some f => function p f isDerived
    | none =>
      if isDerived then
        -- constructor(...args) { super(...args) }
        function p { name := none, arrow := false, async := false, generator := false, params := [], rest := some (.target (.name "%args")),
                     body := [.expr (.call .super false [.spread (.name "%args")])] } true
      else pure ⟨fun _ _ _ _ _ => return .undef⟩
  let code ← w.addCode code
  let methods ← c.elements.filterMapM fun
    | .method s k kind f => do
      if (match k with | .name "constructor" => !s | _ => false) then return none
      let name := nameOfKey k kind
      let k ← key p k
      let f ← closure p f true name
      return some fun (env : Env) (proto self : Nat) => do
        let at_ := if s then self else proto
        addMethod r at_ (← k env) kind (← f env (.obj at_)) false
    | _ => return none
  let fieldsOf (static : Bool) : M σ (Option Nat) := do
    let parts := c.elements.filter fun
      | .field s _ _ => s == static
      | .block _ => static
      | _ => false
    if parts.isEmpty then return none
    let q := p.enter [] [] true
    let parts ← parts.mapM fun
      | .field _ k init => do
        let name := nameOfKey k .method
        let k ← key q k
        let init ← init.mapM (namedExpr q name)
        pure fun (env : Env) (this : Value) => do
          let .obj i := this | r.typeError
          let v ← match init with | some e => e env | none => pure .undef
          discard (r.define i (← k env) { value := v })
      | .block ss => do
        let q := q.enter (varNames ss ++ lexicalNames ss) (constsOf ss)
        let n := (q.scopes.headD {}).size
        let hoisted ← functions q ss
        let b ← statements q ss
        pure fun env _ => do
          let env := (← w.push (Array.replicate n .undef)) :: env
          for h in hoisted do h env
          discard (b env)
      | _ => pure fun _ _ => return ()
    some <$> w.addCode ⟨fun env this self _ _ => do
      let env := (← w.push #[this, self, .undef, .undef]) :: env
      for q in parts do q env this
      return .undef⟩
  let fields ← fieldsOf false
  let statics ← fieldsOf true
  return fun env => do
    let env ← if inner then pure ((← w.push #[.none]) :: env) else pure env
    let (protoParent, self) : Option Nat × Nat ← match parent with
      | none => pure (some Known.objectProto.at, Known.functionProto.at)
      | some e => do
        match ← e env with
        | .null => pure (none, Known.functionProto.at)
        | .obj i => do
          unless ← r.isCallable (.obj i) do r.typeError
          match ← r.getName (.obj i) "prototype" with
          | .obj j => pure (some j, i)
          | .null => pure (none, i)
          | _ => r.typeError
        | _ => r.typeError
    let .obj proto ← r.alloc { proto := protoParent } | unknown "a class"
    let f ← r.alloc { proto := some self, props := .ofList [(.str "prototype", { value := .obj proto, writable := false, enumerable := false, configurable := false })]
                      kind := .func ({code, env, home := .obj proto, isConstructor := true, isClass := true, isDerived, fields, name := if hasName then none else name, length := (ctor.map lengthOf).getD 0 } : Closure) }
    let .obj i := f | return f
    discard (r.define proto (.str "constructor") { value := f, enumerable := false })
    for m in methods do m env proto i
    if inner then w.write env 0 0 f
    if let some id := statics then discard ((← w.codes.get)[id]!.run env f f .undef #[])
    return f

/-- Statements in a row. -/
partial def statements (p : Place σ) (ss : List Stmt) : M σ (Act σ) := do
  let acts ← (ss.filter fun | .func _ | .empty | .directive _ => false | _ => true).mapM (stmt p · [])
  match acts with
  | [] => return fun _ => return .normal
  | [a] => return a
  | acts => return go acts
where
  go : List (Act σ) → Act σ
    | [], _ => return .normal
    | a :: as, env => do
      match ← a env with
      | .normal => go as env
      | d => return d

/-- Statements between braces, with variables of their own. -/
partial def block (p : Place σ) (ss : List Stmt) : M σ (Act σ) := do
  let names := lexicalNames ss
  let c := p.world.prices
  p.world.costs (c.blockOf * (names.length + 1) + 3 * c.letter * (names.map moreLetters).sum)
  if names.isEmpty then
    let hoisted ← functions p ss
    let b ← statements p ss
    if hoisted.isEmpty then return b
    return fun env => do
      for h in hoisted do h env
      b env
  mustBeDeclaredOnce [] names
  let q := p.enter names (constsOf ss) false names
  let frame := Array.replicate (q.scopes.headD {}).size Value.none
  let hoisted ← functions q ss
  let b ← statements q ss
  return fun env => do
    let env := (← p.world.push frame) :: env
    for h in hoisted do h env
    b env

partial def declare (p : Place σ) (isVar : Bool) (ds : List Slot) : M σ (Env → M σ Unit) := do
  let ds ← ds.filterMapM fun
    | .slot t (some e) => do
      let name := match t with | .target t => nameOfTarget t | _ => some ""
      let t ← pattern p t
      let e ← namedExpr p name e
      return some fun (env : Env) => do t env (← e env)
    | .slot t none => do
      if isVar then return none
      let t ← pattern p t
      return some fun env => t env .undef
    | .hole => return none
  match ds with
  | [d] => return d
  | ds => return fun env => for d in ds do d env

partial def stmt (p : Place σ) (s : Stmt) (labels : List String) : M σ (Act σ) := do
  let w := p.world
  let r := w.rt
  w.costs 15
  match s with
  | .expr e =>
    let e ← expr p e
    return fun env => do discard (e env); return .normal
  | .decl kind ds =>
    let d ← declare p (kind == .var) ds
    return fun env => do d env; return .normal
  | .class_ c =>
    let e ← class_ p c
    match c.name.bind p.find? with
    | some (d, i, _) => return fun env => do w.write env d i (← e env); return .normal
    | none => return fun _ => unknown "a class without a name"
  | .block ss => block p ss
  | .func _ | .empty | .directive _ => return fun _ => return .normal
  | .if_ c a b =>
    let c ← condition p c
    let a ← w.counted (stmt p a [])
    match b with
    | none => return fun env => do if ← c env then a env else return .normal
    | some b =>
      let b ← w.counted (stmt p b [])
      return fun env => do if ← c env then a env else b env
  | .for_ start test step body =>
    let names := match start with
      | some (.decl .let_ ds) | some (.decl .const ds) => slotNames ds
      | _ => []
    if names.isEmpty then
      let start ← start.mapM (stmt p · [])
      let loop ← loop p labels test step body (pure ·)
      return fun env => do
        if let some s := start then discard (s env)
        loop env
    let q := p.enter names (match start with | some (.decl .const _) => names | _ => []) false names
    let n := (q.scopes.headD {}).size
    let start ← start.mapM (stmt q · [])
    -- A function that is made in the loop keeps the variables of its round.
    let needsCopy := hasFunction (body :: (test.toList ++ step.toList).map .expr)
    let next (env : Env) : M σ Env := do
      match env with
      | f :: rest => do
        let fr := (← w.frames.get)[f]!
        return (← w.push fr) :: rest
      | [] => return []
    let loop ← loop q labels test step body (if needsCopy then next else pure) 0
    return fun env => do
      let env := (← w.push (Array.replicate n .none)) :: env
      if let some s := start then discard (s env)
      loop env
  | .while_ c body => loop p labels (some c) none body (pure ·)
  | .doWhile body c =>
    let body ← w.counted (stmt p body []) 20
    let c ← w.counted (condition p c)
    return fun env => do
      repeat
        r.burn
        match ← body env with
        | .normal => pure ()
        | .brk none => return .normal
        | .cont none => pure ()
        | .cont (some l) => unless labels.contains l do return .cont (some l)
        | d => return d
        unless ← c env do break
      return .normal
  | .forIn start e body =>
    w.costs 300
    let (q, bind) ← head p start
    let e ← expr p e
    let body ← w.counted (stmt q body []) 500
    return fun env => do
      let v ← e env
      for x in ← r.inNames v do
        r.burn
        -- One that was deleted meanwhile isn't visited.
        if let .obj i := v then
          unless (← r.lookup i (.str x)).isSome do continue
        let env ← bind env (.str x)
        match ← body env with
        | .normal | .cont none => pure ()
        | .brk none => return .normal
        | .cont (some l) => unless labels.contains l do return .cont (some l)
        | d => return d
      return .normal
  | .forOf false start e body =>
    w.costs 390
    let (q, bind) ← head p start
    let e ← expr p e
    let body ← w.counted (stmt q body []) 380
    let run (env : Env) (v : Value) : M σ (Option Done) := do
      r.burn
      let env ← bind env v
      match ← body env with
      | .normal | .cont none => return none
      | .brk none => return some .normal
      | .cont (some l) => if labels.contains l then return none else return some (.cont (some l))
      | d => return some d
    return fun env => do
      let v ← e env
      match ← r.elements? v with
      | some _ =>
        let .obj i := v | return .normal
        let mut j := 0
        repeat
          let some es ← r.elements? (.obj i) | break
          if j ≥ es.size then break
          if let some d ← run env (readAt es j) then return d
          j := j + 1
        return .normal
      | none =>
        let it ← r.iteratorOf v
        repeat
          let some x ← r.nextOf it | break
          if let some d ← run env x then
            r.close it
            return d
        return .normal
  | .forOf true .. => return fun _ => unknown "for await"
  | .return_ none => return fun _ => return .ret .undef
  | .return_ (some e) =>
    let e ← expr p e
    return fun env => return .ret (← e env)
  | .break_ l => return fun _ => return .brk l
  | .continue_ l => return fun _ => return .cont l
  | .throw e =>
    let e ← expr p e
    return fun env => do throw (.thrown (← e env))
  | .try_ body handler finalizer =>
    let body ← block p body
    let handler ← handler.mapM fun h => do
      let names := (h.param.map patternNames).getD []
      let q := if names.isEmpty then p else p.enter names
      let bind ← h.param.mapM (pattern q)
      let n := (q.scopes.headD {}).size
      let b ← w.counted (block q h.body)
      pure fun (env : Env) (v : Value) => do
        let env ← if names.isEmpty then pure env else pure ((← w.push (Array.replicate n .undef)) :: env)
        if let some bind := bind then bind env v
        b env
    let finalizer ← finalizer.mapM (block p)
    let caught (env : Env) : M σ Done := match handler with
      | none => body env
      | some h => do match ← w.caught (body env) with
        | .ok d => return d
        | .error v => h env v
    match finalizer with
    | none => return caught
    | some f => return fun env => do
      let d ← w.caught (caught env)
      match ← f env with
      | .normal => match d with
        | .ok d => return d
        | .error v => throw (.thrown v)
      | d => return d
  | .switch e cases =>
    let e ← expr p e
    let all := cases.flatMap (·.body)
    let names := lexicalNames all
    let q := if names.isEmpty then p else p.enter names (constsOf all) false names
    let n := (q.scopes.headD {}).size
    let hoisted ← functions q all
    let tests ← cases.mapM fun c => c.test.mapM fun t => w.counted (expr q t) 20
    let bodies ← cases.mapM fun c => w.counted (statements q c.body)
    let default := cases.findIdx? (·.test.isNone)
    return fun env => do
      let v ← e env
      let env ← if names.isEmpty then pure env else pure ((← w.push (Array.replicate n .none)) :: env)
      for h in hoisted do h env
      let mut start := default
      for (t, i) in tests.zipIdx do
        if let some t := t then
          if strictEq v (← t env) then
            start := some i
            break
      if let some i := start then
        for b in bodies.drop i do
          match ← b env with
          | .normal => pure ()
          | .brk none => return .normal
          | d => return d
      return .normal
  | .labelled l s =>
    let s ← stmt p s (l :: labels)
    return fun env => do
      match ← s env with
      | .brk (some l') => if l' == l then return .normal else return .brk (some l')
      | d => return d
  | _ => return fun _ => unknown "a statement"

/-- A loop with a condition at its start. `next` makes the frame of the next round. -/
partial def loop (p : Place σ) (labels : List String) (test step : Option Expr) (body : Stmt) (next : Env → M σ Env) (more : Nat := 20) : M σ (Act σ) := do
  let r := p.world.rt
  let w := p.world
  let test ← test.mapM fun t => w.counted (condition p t) 0 w.prices.inLoop
  let step ← step.mapM fun s => w.counted (expr p s) 0 w.prices.inLoop
  let body ← w.counted (stmt p body []) more
  return fun env => do
    let mut env := env
    repeat
      r.burn
      if let some t := test then unless ← t env do break
      match ← body env with
      | .normal | .cont none => pure ()
      | .brk none => return .normal
      | .cont (some l) => unless labels.contains l do return .cont (some l)
      | d => return d
      env ← next env
      if let some s := step then discard (s env)
    return .normal

/-- The start of `for`-`in` and `for`-`of`: where its body stands, and what gives the variables a value. -/
partial def head (p : Place σ) (start : ForStart) : M σ (Place σ × (Env → Value → M σ Env)) := do
  match start with
  | .decl .var t _ | .assign t =>
    let t ← pattern p t
    return (p, fun env v => do t env v; return env)
  | .decl kind t _ =>
    let names := patternNames t
    let q := p.enter names (if kind == .const then names else [])
    let n := (q.scopes.headD {}).size
    let t ← pattern q t
    return (q, fun env v => do
      let env := (← p.world.push (Array.replicate n .none)) :: env
      t env v
      return env)

end

end

/-! ## Running -/

/-- How a run ended. -/
inductive Ending where
  | normal
  | threw (what : String)
  | unknown (why : String)
  | fuel
deriving BEq, Repr, Inhabited

structure Report where
  /-- What was shown, in its order. -/
  shown : Array String
  ending : Ending
  /-- How much was done. -/
  used : Nat
  /-- What the parts were that the script had looked at. -/
  probes : Array Seen := #[]
  /-- At the end, what can be reached has the same shape as some clicks before. -/
  isSteady : Bool := true
  /-- About how many steps the machine would take, until the page waits or ends, and for each event. -/
  work : Array Nat := #[]
  /-- Variables that no declaration makes, and those of them that the script needed before they were there. -/
  loose : Array String := #[]
  early : Array String := #[]
deriving Inhabited

/-- The pages that the minifier knows. -/
inductive Page where
  | print
  /-- A page with a button that is clicked so many times. What it shows comes again after `period` clicks, if that is known. -/
  | button (clicks : Nat) (period : Nat := 1)

/-- What an error says that nobody caught. -/
def describe {σ : Type} (r : Rt σ) (v : Value) : M σ String := do
  match v with
  | .obj i =>
    match (← r.obj i).kind with
    | .error known =>
      let n ← r.toStr (← r.getName v "name")
      if known then return s!"{n}: {← r.toStr (← r.getName v "message")}" else return s!"{n} of the engine"
    | _ => unknown "an object that was thrown"
  | .sym _ => unknown "a Symbol that was thrown"
  | v => return s!"{typeName false v} {← r.toStr v}"

/-! ## Whether a page comes back to a state

The check of a page lists its states. When something grows with every click, they never come to an end, and the check says no after a long time. So the search asks about
the shape of what can be reached: which objects there are, what is in them and where they lead, without the values of Numbers and Strings. -/

/-- What was reached, each with its number in the order of the walk, and a hash of everything so far. -/
structure Walk where
  objects : Std.HashMap Nat Nat := {}
  frames : Std.HashMap Nat Nat := {}
  /-- What is still to be looked at: objects, and frames. -/
  next : Array (Bool × Nat) := #[]
  hash : UInt64 := 0xCBF29CE484222325
deriving Inhabited

namespace Walk

abbrev W := StateM Walk

def add (x : Nat) : W Unit := modify fun s => { s with hash := mixHash s.hash x.toUInt64 }

/-- Objects that are there from the start go by their places, and the others by the order in which they are reached. -/
def value (base : Nat) : Value → W Unit
  | .undef => add 1
  | .null => add 2
  | .bool b => add (if b then 3 else 4)
  | .num _ => add 5
  | .str _ => add 6
  | .big _ => add 7
  | .none => add 8
  | .sym i => do add 9; add i
  | .obj i => do
    if i < base then add 10; add i else
    add 11
    match (← get).objects[i]? with
    | some n => add n
    | none => modify fun s => { s with objects := s.objects.insert i s.objects.size, next := s.next.push (true, i) }

def frame (i : Nat) : W Unit := do
  add 12
  match (← get).frames[i]? with
  | some n => add n
  | none => modify fun s => { s with frames := s.frames.insert i s.frames.size, next := s.next.push (false, i) }

def entries (base : Nat) (m : Entries) : W Unit := do
  for (k, v) in m.items do
    unless k matches .none do value base k; value base v

def object (base : Nat) (o : Obj) : W Unit := do
  value base (match o.proto with | some p => .obj p | none => .null)
  add o.level
  match o.kind with
  | .plain => add 20
  | .array es => do add 21; es.forM (value base)
  | .func c => do
    add 22; add c.code
    c.env.forM frame
    value base c.home
  | .native i => do add 23; add i
  | .bound f this as => do add 24; value base f; value base this; as.forM (value base)
  | .error _ => add 25
  | .map m => do add 26; entries base m
  | .set m => do add 27; entries base m
  | .weak m => do add 28; entries base m
  | .box v => do add 29; value base v
  | .iter .. => add 30
  | .regexp s f => do add 35; add s.hash.toNat; add f.hash.toNat
  | .date _ => add 36
  | .buffer bytes => do add 37; add bytes.size
  | .view t b start n => do add 38; add t.size; value base (.obj b); add start; add n
  | .promise _ => add 31
  | .settler _ b => do add 32; add (if b then 1 else 0)
  | .generator _ => add 33
  | .host _ => add 34
  for (k, p) in o.props.items do
    match k with
    | .str s => add s.hash.toNat
    | .sym i => do add 40; add i
    value base p.value
    if p.isAccessor then value base p.setter

end Walk

/-- The shape of what can be reached from some values, as a hash. An object of the standard counts when the script gave it something. -/
partial def shapeOf (heap : Array Obj) (frames : Array (Array Value)) (roots : Array Value) : UInt64 :=
  let atStart := start.1
  let changed := (List.range atStart.size).filter fun i => heap[i]!.props.items.size != atStart[i]!.props.items.size
  let begin_ : Walk.W Unit := do
    for i in changed do Walk.add i; Walk.object atStart.size heap[i]!
    roots.forM (Walk.value atStart.size)
  let rec go (i : Nat) : Walk.W Unit := do
    match (← get).next[i]? with
    | none => return ()
    | some (true, o) => Walk.object atStart.size heap[o]!
    | some (false, f) => frames[f]!.forM (Walk.value atStart.size)
    go (i + 1)
  ((do begin_; go 0 : Walk.W Unit).run {}).2.hash

namespace World
variable {σ : Type} (w : World σ)

/-- The shape of what the page can still reach. -/
def shape : M σ UInt64 := do
  let frames ← w.frames.get
  return shapeOf (← w.heap.get) frames ((← w.listeners.get) ++ frames[0]!)

/-- Does something, and says how it ended. -/
def attempt (act : M σ Unit) : M σ Ending := tryCatch (do act; return .normal) fun
  | .thrown v => tryCatch (do return .threw (← describe w.rt v)) fun
    | .thrown _ => return .unknown "an error of an error"
    | .unknown why => return .unknown why
    | .fuel => return .fuel
  | .unknown why => return .unknown why
  | .fuel => return .fuel

/-- Whether a script asks for the global object: by its name, or as *this* outside of all functions. -/
def asksForGlobal (ss : Script) : Bool :=
  !(gathered (fun | .name "globalThis" => [()] | _ => []) ss).isEmpty ||
    usesOwn { name := none, arrow := true, async := false, generator := false, params := [], rest := none, body := ss }

/-- Runs a script from its start to its end. -/
def script (globals : Std.HashMap String Value) (ss : Script) : M σ Unit := do
  let isStrict := ss.any fun | .directive t => (t.drop 1).dropLast == Source.ofString "use strict" | _ => false
  let global := match globals["%global"]? with
    | some (.obj o) => if asksForGlobal ss then some o else none
    | _ => none
  let names := if global.isSome then lexicalNames ss else varNames ss ++ lexicalNames ss
  mustBeDeclaredOnce (varNames ss) (lexicalNames ss)
  let p := { (({ world := w, globals } : Place σ).enter names (constsOf ss) false (lexicalNames ss)).asCall true with strict := isStrict, global }
  if let some o := global then
    for x in ["print", "document"] do
      if let some v := globals[x]? then discard (w.rt.define o (.str x) { value := v })
    for x in varNames ss do
      if (← w.rt.getOwn o (.str x)).isNone then discard (w.rt.define o (.str x) { value := .undef, configurable := false })
  let scope := p.scopes.headD {}
  let frame := (lexicalNames ss).foldl (fun (a : Array Value) x => a.set! (scope.slots.getD x 0) .none) (Array.replicate scope.size .undef)
  w.cost.set 0
  let hoisted ← functions p ss
  let body ← statements p ss
  let env : Env := [← w.push frame]
  w.work.modify (· + (← w.cost.get))
  for h in hoisted do h env
  discard (body env)

/-- The jobs of promises run when the script, or what listens to a click, has come to its end. -/
def drain : M σ Unit := do
  let mut i := 0
  repeat
    let some job := (← w.jobs.get)[i]? | break
    w.depth.set 0
    w.rt.burn
    job
    i := i + 1
  w.jobs.set #[]
  if (← w.promises.get).any fun p => p.status == .rejected && !p.isHandled then unknown "a rejection that nobody handles"

/-- One click after the other, and what listens to them. An error ends only the listener that throws it, and the page shows it. Says whether the shape of the page is the
same at the end as `period` clicks before. -/
def visit (button : Value) (clicks period : Nat) : M σ (Ending × Bool) := do
  let mut before : UInt64 := 0
  w.marks.modify (·.push (← w.work.get))
  for i in [0:clicks] do
    if i + period == clicks then before ← w.shape
    w.rt.append "\x00click"
    for f in ← w.listeners.get do
      match ← w.attempt (discard (w.rt.call f button #[])) with
      | .threw what => w.rt.append s!"\x00error {what}"
      | .normal => pure ()
      | e => return (e, true)
      match ← w.attempt w.drain with
      | .normal => pure ()
      | e => return (e, true)
    w.marks.modify (·.push (← w.work.get))
  return (.normal, (← w.shape) == before)

/-- Runs a script on a page, and what follows there. -/
def whole (page : Page) (globals : Std.HashMap String Value) (ss : Script) : M σ (Ending × Bool) := do
  let ending ← w.attempt (w.script globals ss)
  unless ending matches .normal | .threw _ do return (ending, true)
  let drained ← w.attempt w.drain
  unless drained == .normal do return (drained, true)
  match page with
  | .print => return (ending, true)
  | .button clicks period =>
    if let .threw what := ending then w.rt.append s!"\x00error {what}"
    w.visit (globals.getD "%button" .undef) clicks period

/-- Empties a world. A function holds the world that it lives in, and the world holds the function. Nobody would ever free such a circle, and the search makes one for
each variant. -/
def forget : M σ Unit := do
  w.codes.set #[]
  w.heap.set #[]
  w.frames.set #[]
  w.listeners.set #[]
  w.jobs.set #[]
  w.promises.set #[]
  w.generators.set #[]

end World

/-- How much each stretch between two marks is. -/
def stretches (marks : Array Nat) : Array Nat := marks.mapIdx fun i n => if i == 0 then n else n - marks[i - 1]!

/-- Runs a script on a page with so much fuel. When `want` says what has to be shown, a run that shows something else stops there. -/
def run (page : Page) (fuel : Nat) (ss : Script) (want : Option (Array String) := none) : Report :=
  match runEST (ε := Exc) (α := Report) fun σ => do
    let (heap, globals) := start
    let w : World σ := { heap := ← ST.mkRef heap, frames := ← ST.mkRef #[#[]], out := ← ST.mkRef #[], fuel := ← ST.mkRef fuel, symbols := ← ST.mkRef #[], registry := ← ST.mkRef #[]
                         listeners := ← ST.mkRef #[], depth := ← ST.mkRef 0, generators := ← ST.mkRef #[], jobs := ← ST.mkRef #[], promises := ← ST.mkRef #[]
                         codes := ← ST.mkRef #[], want, probes := ← ST.mkRef #[], loose := ← ST.mkRef #[], early := ← ST.mkRef #[], work := ← ST.mkRef 0, cost := ← ST.mkRef 0, marks := ← ST.mkRef #[]
                         prices := if page matches .print then someAtOnce else everyStep }
    let globals := match page with
      | .print => globals.insert "print" (globals.getD "%print" .undef)
      | .button .. => globals.insert "document" (globals.getD "%document" .undef)
    -- Something else than what is wanted ends a run wherever it is shown.
    let (ending, isSteady) ← tryCatch (w.whole page globals ss) fun
      | .unknown why => return (.unknown why, true)
      | .fuel => return (.fuel, true)
      | .thrown _ => return (.unknown "an error of the page", true)
    let done ← w.work.get
    let marks ← w.marks.get
    let work := stretches (if page matches .print then #[done] else marks)
    let report : Report := { shown := ← w.out.get, ending, used := fuel - (← w.fuel.get), probes := ← w.probes.get, isSteady, loose := ← w.loose.get, early := ← w.early.get, work }
    w.forget
    return report
  with
  | .ok r => r
  | .error _ => { shown := #[], ending := .unknown "nothing", used := 0 }

/-- Whether a run is known to the end and shows what another one showed. Where that one came back to the shape that it had before, this one has to do that, too. -/
def Report.same (a want : Report) : Bool :=
  a.ending == want.ending && (match a.ending with | .normal | .threw _ => true | _ => false) && a.shown == want.shown && (a.isSteady || !want.isSteady) &&
    a.early.isEmpty

end Minify.Search.Quick
