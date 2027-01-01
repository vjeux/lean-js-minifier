import Minify.Run.Page
import Minify.Search.Names
import Minify.Search.Quick.Bytes
import Minify.Search.Quick.Dates
import Minify.Search.Quick.RegExp

/-!
# A quick evaluator: what is there from the start

All built-in functions, and the objects that they are on. A name such as `String.prototype.trim` says where a function is. `get size` and `set textContent` are accessors,
and `@@iterator` has a Symbol for its key. What has no dot in its name is a global, and a constructor when there is a prototype with its name.
-/

namespace Minify.Search.Quick

def natives : Array Native := (arrayMethods ++ stringMethods ++ numberMethods ++ mathMethods ++ objectMethods ++ functionMethods ++ collectionMethods "Map" true false ++
  collectionMethods "Set" false false ++ collectionMethods "WeakMap" true true ++ collectionMethods "WeakSet" false true ++ promiseMethods ++ otherMethods ++
  regexpMethods ++ dateMethods ++ byteMethods).toArray

/-- Names that the global object of a browser has, or inherits. What it does to give one of them a value depends on the browser. -/
def namesOfThePage : NameSet := .ofList ((_root_.Minify.Names.ofTheGlobal.splitOn " ").filter (· != "") ++ _root_.Minify.Page.inheritedNames.map fun x => Facts.Source.toText x.units)

/-- The prototypes by their names, in the order of `Known`. -/
def knownNames : List (String × Option Known) := [
  ("Object.prototype", none), ("Function.prototype", some .objectProto), ("Array.prototype", some .objectProto), ("String.prototype", some .objectProto),
  ("Number.prototype", some .objectProto), ("Boolean.prototype", some .objectProto), ("Symbol.prototype", some .objectProto), ("BigInt.prototype", some .objectProto),
  ("%IteratorPrototype%", some .objectProto), ("%ArrayIteratorPrototype%", some .iteratorProto), ("Map.prototype", some .objectProto), ("Set.prototype", some .objectProto),
  ("%GeneratorPrototype%", some .iteratorProto),
  ("WeakMap.prototype", some .objectProto), ("WeakSet.prototype", some .objectProto), ("Promise.prototype", some .objectProto), ("RegExp.prototype", some .objectProto),
  ("Date.prototype", some .objectProto), ("ArrayBuffer.prototype", some .objectProto), ("DataView.prototype", some .objectProto), ("%TypedArray%.prototype", some .objectProto)] ++
  ElementType.all.map (fun t => (t.name ++ ".prototype", some .typedArrayProto)) ++ [
  ("Error.prototype", some .objectProto), ("TypeError.prototype", some .errorProto), ("RangeError.prototype", some .errorProto), ("ReferenceError.prototype", some .errorProto),
  ("SyntaxError.prototype", some .errorProto), ("EvalError.prototype", some .errorProto), ("URIError.prototype", some .errorProto)]

-- The places of `Known` are those in this list.
#guard knownNames.length == Known.uriErrorProto.at + 1
#guard (knownNames[Known.bigUint64Proto.at]?.map (·.1)) == some "BigUint64Array.prototype"
#guard (knownNames[Known.errorProto.at]?.map (·.1)) == some "Error.prototype"

/-- The names of the properties that the standard gives to each of its objects. -/
def ofTheStandard : List (String × List String) := Ecma.Gen.Es2026.AnnexB.program.intrinsics.toList.map fun (id, i) =>
  ((String.ofList (id.bytes.map Char.ofNat)).replace "%" "", i.properties.filterMap keyOf)

/-- The heap at the start, and the global names. -/
def start : Array Obj × Std.HashMap String Value := Id.run do
  let mut heap : Array Obj := (knownNames.map fun (n, p) => ({ proto := p.map Known.at, kind := if n == "Array.prototype" then .array #[] else .plain } : Obj)).toArray
  let mut names : Std.HashMap String Nat := .ofList (knownNames.zipIdx.map fun (p, i) => (p.1, i))
  let mut globals : Std.HashMap String Value := {}
  let hidden (v : Value) : Property := { value := v, enumerable := false }
  for ns in ["Math", "JSON", "document", "button"] do
    names := names.insert ns heap.size
    heap := heap.push { proto := some Known.objectProto.at, kind := if ns == "document" || ns == "button" then .host ns else .plain }
  let order := (natives.toList.zipIdx.map fun (n, i) => (n.name, i)).mergeSort fun a b => (a.1.splitOn ".").length ≤ (b.1.splitOn ".").length
  for (name, id) in order do
    let parts := name.splitOn "."
    let last := parts.getLastD ""
    let owner := ".".intercalate parts.dropLast
    let own := if last.startsWith "@@" then s!"[Symbol.{last.drop 2}]" else last
    let f : Obj := { proto := some Known.functionProto.at, kind := .native id, props := .ofList [(.str "name", { value := .str own, writable := false, enumerable := false })] }
    let v : Value := .obj heap.size
    names := names.insert name heap.size
    heap := heap.push f
    if owner.isEmpty then
      if last != "print" && last != "%probe" then globals := globals.insert last v
      -- A constructor has its prototype.
      if let some p := names[name ++ ".prototype"]? then
        let prototype : Property := { value := .obj p, writable := false, enumerable := false, configurable := false }
        heap := heap.modify (heap.size - 1) fun o => { o with props := o.props.set (.str "prototype") prototype }
        heap := heap.modify p fun o => { o with props := o.props.set (.str "constructor") (hidden v) }
    else if let some o := names[owner]? then
      let isPage := owner == "document" || owner == "button"
      let (key, prop) : Key × Property :=
        if last.startsWith "@@" then (.sym (((wellKnownSymbols.find? (·.1 == (last.drop 2).toString)).map (·.2)).getD 0), hidden v)
        else if last.startsWith "get " then (.str (last.drop 4).toString, { value := v, isAccessor := true, enumerable := false })
        else if last.startsWith "set " then (.str (last.drop 4).toString, { value := .undef, setter := v, isAccessor := true })
        else (.str last, if isPage then { value := v } else hidden v)
      heap := heap.modify o fun o => { o with props := match o.props.get? key with
        | some old =>
          if old.isAccessor && prop.isAccessor then
            let setter := if isUndef prop.setter then old.setter else prop.setter
            o.props.set key { old with setter, value := if isUndef prop.value then old.value else prop.value }
          else o.props.set key prop
        | none => o.props.set key prop }
  let add (o : String) (ps : List (Key × Property)) (heap : Array Obj) : Array Obj := match names[o]? with
    | some i => heap.modify i fun o => { o with props := ps.foldl (fun t (k, p) => t.set k p) o.props }
    | none => heap
  let fixed (v : Value) : Property := { value := v, writable := false, enumerable := false, configurable := false }
  let methodOf (x : String) : Value := match names[x]? with | some i => .obj i | none => .undef
  heap := add "Array.prototype" [(.sym 0, hidden (methodOf "Array.prototype.values"))] heap
  heap := add "String.prototype" [(.str "trimLeft", hidden (methodOf "String.prototype.trimStart")), (.str "trimRight", hidden (methodOf "String.prototype.trimEnd"))] heap
  let tag (s : String) : Key × Property := (.sym 4, { value := .str s, writable := false, enumerable := false })
  heap := add "Map.prototype" [(.sym 0, hidden (methodOf "Map.prototype.entries")), tag "Map"] heap
  heap := add "Set.prototype" [(.sym 0, hidden (methodOf "Set.prototype.values")), (.str "keys", hidden (methodOf "Set.prototype.values")), tag "Set"] heap
  heap := add "Math" ([("PI", 3.141592653589793), ("E", 2.718281828459045), ("LN2", 0.6931471805599453), ("LN10", 2.302585092994046), ("LOG2E", 1.4426950408889634),
    ("LOG10E", 0.4342944819032518), ("SQRT2", 1.4142135623730951), ("SQRT1_2", 0.7071067811865476)].map fun (k, v) => (.str k, fixed (.num v))) heap
  heap := add "Number" ([("MAX_SAFE_INTEGER", 9007199254740991), ("MIN_SAFE_INTEGER", -9007199254740991), ("EPSILON", 2.220446049250313e-16), ("POSITIVE_INFINITY", 1.0 / 0.0),
    ("NEGATIVE_INFINITY", -1.0 / 0.0), ("NaN", nan), ("MAX_VALUE", 1.7976931348623157e308), ("MIN_VALUE", 5e-324)].map fun (k, v) => (.str k, fixed (.num v))) heap
  heap := add "Symbol" (wellKnownSymbols.map fun (k, i) => (.str k, fixed (.sym i))) heap
  for (e, _) in knownNames.drop Known.errorProto.at do
    let name := ((e.splitOn ".").headD "")
    heap := add e [(.str "name", hidden (.str name)), (.str "message", hidden (.str ""))] heap
  heap := add "document" [(.str "%button", { value := methodOf "button", enumerable := false })] heap
  -- What isn't here is there all the same, with a value that isn't known.
  for (owner, keys) in ofTheStandard do
    if let some i := [owner, s!"%{owner}%", if owner == "Iterator.prototype" then "%IteratorPrototype%" else ""].findSome? (names[·]?) then
      heap := heap.modify i fun o => { o with props := keys.foldl (fun t k => if (t.get? (.str k)).isSome then t else t.set (.str k) { value := .none, enumerable := false }) o.props }
  -- Which of these objects have more in an engine.
  for (name, role) in Minify.BuiltIns.objects do
    let n := String.ofList (name.bytes.map Char.ofNat)
    if let some i := [n, n.replace "TypedArray" "%TypedArray%", if n == "Iterator.prototype" then "%IteratorPrototype%" else ""].findSome? (names[·]?) then
      let more := (_root_.Minify.BuiltIns.withMore.filter fun object => name == object || name == _root_.Minify.BuiltIns.prototypeOf object).flatMap fun object =>
        (_root_.Minify.BuiltIns.ofEngines object).map fun x => Facts.Source.toText x.units
      let guard : Guard := match role with
        | .shared => .shared more
        | .prototype _ => .prototype more
        | .ofErrors => .errors
        | .ofFunctions => .functions
        | .plain => .plain
      heap := heap.modify i fun o => { o with guard }
  for x in ["Math", "JSON"] do globals := globals.insert x (methodOf x)
  globals := globals.insert "undefined" .undef
  globals := globals.insert "NaN" (.num nan)
  globals := globals.insert "Infinity" (.num (1.0 / 0.0))
  globals := globals.insert "%probe" (methodOf "%probe")
  globals := globals.insert "%print" (methodOf "print")
  globals := globals.insert "%document" (methodOf "document")
  globals := globals.insert "%button" (methodOf "button")
  -- The global object is asked for by few scripts. It has the same things once more.
  let all : Value := .obj heap.size
  let props := globals.toList.filterMap fun (x, v) => if x.startsWith "%" then none else
    some (Quick.Key.str x, if x == "undefined" || x == "NaN" || x == "Infinity" then fixed v else hidden v)
  heap := heap.push { proto := some Known.objectProto.at, props := (props ++ [(Quick.Key.str "globalThis", hidden all)]).foldl (fun t (k, p) => t.set k p) {} }
  globals := globals.insert "%global" all
  return (heap, globals)

end Minify.Search.Quick
