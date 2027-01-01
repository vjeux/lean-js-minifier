import Minify.Run.Page
import Minify.Search.Certify
import Minify.Search.Compute

/-!
# What real engines say

lean-web has a collection of small programs in which an engine does something else than another one, or than the standard, each with what the real engines printed (`tests/profiles`
there). For many of them lean-web's model doesn't do yet as some engine does. Here they run on the page that prints. It may say what the engine says, or stop. It must not say
anything else: a script whose answer is known wrong would be taken for one that prints that answer (spec 010 FR9).
-/

namespace Minify.Engines

open Ecma Ecma.Machine
open Facts (Source)

def engines : List (String × EcmaEngine.Profile) := [("v8", .v8), ("spidermonkey", .spidermonkey), ("javascriptcore", .javascriptcore)]

/-- A program, and what it prints in each engine. -/
structure Case where
  isStrict : Bool
  program : String
  prints : List (String × List String)

/-- The engines that a line names, when it says whose lines come next. lean-web has a profile for test262, too, which is no engine. -/
def namesIn (line : String) : Option (List String) :=
  let all := engines.map (·.1) ++ ["test262"]
  if !line.endsWith ":" then none else
    let names := (line.dropEnd 1).toString.splitOn ", "
    if names == ["all"] then some all else if names.all all.contains then some names else none

/-- A program of the collection, or why it can't run on a page: it is a module, it is only parsed, it is more than one script, or it asks for the test host. -/
def Case.read (text : String) : Except String Case := do
  let [body, answers] := text.splitOn "\n/* " | throw "no answers"
  let lines := body.splitOn "\n"
  let top := lines.takeWhile (·.startsWith "//")
  if top.contains "// parse" then throw "only parsed"
  if top.contains "// mode: module" then throw "a module"
  if lines.contains "// later" then throw "several scripts"
  if (body.splitOn "$262").length > 1 then throw "asks for the test host"
  let mut prints : List (String × List String) := []
  let mut names : List String := []
  for line in answers.splitOn "\n" do
    if line == "*/" then break
    match namesIn line with
    | some ns =>
      names := ns
      prints := prints ++ ns.map (·, [])
    | none => prints := prints.map fun (n, ls) => (n, if names.contains n then ls ++ [line] else ls)
  return { isStrict := top.contains "// mode: strict", program := body, prints }

def errorNames : List String := ["AggregateError", "Error", "EvalError", "InternalError", "RangeError", "ReferenceError", "SyntaxError", "TypeError", "URIError"]

/-- The lines that a run shows: what it prints, and then how the script ended, when it threw something that nothing caught. -/
def linesOf (shown : Shown) : List String :=
  let printed := shown.log.flatMap fun
    | e@(.effect ..) => ((Search.lineOf e).getD "?").splitOn "\n"
    | .error .. => []
  let thrown := shown.log.filterMap fun
    | .error _ _ told =>
      if told.startsWith "in a promise: " then none else
        let name := ((told.splitOn "error of class \"").getD 1 "").takeWhile (· != '"') |>.toString
        some (if errorNames.contains name then s!"throws {name}" else "throws something else")
    | _ => none
  printed ++ thrown.take 1

/-- What a script shows on the page in one engine, or why the run comes to no end. -/
def say (budget : Nat) (p : EcmaEngine.Profile) (src : Source) : Except String (List String) :=
  let S := Page.page p
  match run budget S.P S.H (S.start src) [] with
  | .done _ c _ => .ok (linesOf (shown (S.observe c)))
  | .stop why c _ => .error s!"{Search.describe why} {Search.whereIs c.frames}"
  | .needsChoice c => .error s!"a choice {Search.whereIs c.frames}"
  | .outOfSteps .. => .error "too many steps"

/-- What became of a program in one engine. -/
inductive Answer where
  | same
  | stops (why : String)
  | other (theirs ours : String)

def answer (budget : Nat) (prelude : String) (c : Case) (p : EcmaEngine.Profile) (theirs : List String) : Answer :=
  let src := (if c.isStrict then "'use strict';\n" else "") ++ prelude ++ "\n" ++ c.program
  match say budget p (Source.ofString src) with
  | .error why => .stops why
  | .ok ours =>
    if ours == theirs then .same else
      let at_ := ((List.range (max ours.length theirs.length)).find? fun i => ours[i]? != theirs[i]?).getD 0
      .other (theirs[at_]?.getD "nothing more") (ours[at_]?.getD "nothing more")

/-- The engines by the names that people give them. -/
def named : List (String × String) := [("V8", "v8"), ("SpiderMonkey", "spidermonkey"), ("JavaScriptCore", "javascriptcore")]

/-- The answers that are known to be wrong: each row of a table says in which engines a program prints something else than the page. -/
def knownIn (table : String) : Except String (List (String × String)) := do
  let mut known := []
  for line in table.splitOn "\n" do
    if line.startsWith "| `" then
      let _ :: program :: where_ :: _ := line.splitOn "|" | throw s!"no row: {line}"
      for engine in where_.trimAscii.toString.splitOn ", " do
        let some (_, name) := named.find? (·.1 == engine) | throw s!"no engine: {engine}"
        known := known ++ [((program.trimAscii.toString.replace "`" "") ++ ".js", name)]
  return known

/-- Runs all programs of a folder, each for every engine that it has an answer of. It fails when the page says something else than an engine and the table of known ones doesn't have
it, or the other way round. -/
def check (table folder prelude : String) (budget : Nat) (isLong : Bool) : IO UInt32 := do
  let known ← match knownIn (← IO.FS.readFile table) with
    | .ok known => pure known
    | .error why => throw (.userError s!"{table}: {why}")
  let prelude ← IO.FS.readFile prelude
  let files := ((← System.FilePath.readDir folder).map (·.fileName)).filter (·.endsWith ".js") |>.qsort (· < ·)
  let mut skipped := 0
  let mut jobs := #[]
  for f in files do
    match Case.read (← IO.FS.readFile s!"{folder}/{f}") with
    | .error _ => skipped := skipped + 1
    | .ok c =>
      for (name, p) in engines do
        if let some (_, theirs) := c.prints.find? (·.1 == name) then
          jobs := jobs.push (f, name, Task.spawn fun _ => answer budget prelude c p theirs)
  let mut same := 0
  let mut stops := 0
  let mut others := 0
  let mut bad := 0
  let mut seen : List (String × String) := []
  for (f, name, job) in jobs do
    match ← IO.wait job with
    | .same => same := same + 1
    | .stops why =>
      stops := stops + 1
      if isLong then IO.println s!"{f}, {name}: stops: {why}"
    | .other theirs ours =>
      others := others + 1
      seen := (f, name) :: seen
      let isKnown := known.contains (f, name)
      unless isKnown do bad := bad + 1
      if isLong || !isKnown then
        IO.println s!"{f}, {name}: SAYS SOMETHING ELSE{if isKnown then ", as is known" else ""}\n  the engine: {theirs.take 200}\n  the page:   {ours.take 200}"
    (← IO.getStdout).flush
  for (f, name) in known do
    unless seen.contains (f, name) do
      bad := bad + 1
      IO.println s!"{f}, {name}: isn't wrong any more, so it has to leave {table}"
  IO.println <| s!"{files.size} programs, {skipped} of them not for this page. Of {jobs.size} answers {same} are those of the engine, {stops} runs stop, and {others} say something else, " ++
    s!"{others - seen.countP (!known.contains ·)} of them as {table} has it"
  return if bad == 0 then 0 else 1

/-- Scripts that ask for something that a browser may have, or that depends on its version: the run has to stop in every engine, so they come out of the minifier as they are. -/
def checkBrowser (budget : Nat) (files : List String) : IO UInt32 := do
  let mut bad := 0
  for path in files do
    let src := Source.ofString (← IO.FS.readFile path)
    let answers ← (engines.map fun (name, p) => (name, Task.spawn fun _ => say budget p src)).mapM fun (name, t) => return (name, ← IO.wait t)
    match answers.filterMap fun (name, a) => a.toOption.map fun lines => s!"{name} prints {lines}" with
    | [] =>
      let whys := (answers.filterMap fun (_, a) => match a with | .error why => some why | .ok _ => none).eraseDups
      IO.println s!"{path}: stops: {"; ".intercalate whys}"
    | ends =>
      bad := bad + 1
      IO.println s!"WRONG: {path}: {", ".intercalate ends}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

/-- Compares scripts with the first one on the page that prints. Those that show the same have a name that begins with `same`. -/
def checkPage (budget : Nat) (first : String) (others : List String) : IO UInt32 := do
  let wanted := Page.results budget (Source.ofString (← IO.FS.readFile first))
  let mut bad := 0
  unless wanted.all Option.isSome do
    IO.println s!"WRONG: {first}: its run doesn't come to an end"
    bad := 1
  for path in others do
    let src := Source.ofString (← IO.FS.readFile path)
    let isSame ← IO.lazyPure fun _ => Page.agree wanted (Page.results budget src)
    let isRight := isSame == ((path.splitOn "/").getLastD path).startsWith "same"
    unless isRight do bad := bad + 1
    IO.println s!"{if isRight then "" else "WRONG: "}{path}: {if isSame then "the same" else "something else"}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

end Minify.Engines
