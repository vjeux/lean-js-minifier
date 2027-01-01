import Facts.Syntax.Check
import Facts.Syntax.PrintTokens
import Facts.Syntax.Random
import Facts.Syntax.Sketch
import Minify.Check.Engines
import Minify.Check.Names
import Minify.Click
import Minify.Dom

/-!
# Checks

`lake exe minify-check text <file.js>…` prints the tokens of each file with the shortest separators and
compares the trees (spec 050 FR7). That is what transformation T1 (spec 040 FR2) will do; it
has no theorem yet, so the minifier doesn't use it. For each file it says how many bytes the output has
and whether its tree is the input's. An output with another tree is written beside the file.

`lake exe minify-check view <file.js>…` reads each file into the typed tree that the search works on, prints that, and compares what was printed with the file (lean-web-facts spec 050 FR2).
`lake exe minify-check trees <how many>` does the same with random trees, which have every operator in every place of the others (lean-web-facts spec 050 FR3, FR4).

`lake exe minify-check quick <file.js>…` runs each script with the evaluator of the search and with the machine, and compares what they show (spec 040 FR4).

`lake exe minify-check click [--page button|dom] <script.js> <other.js>…` asks for each other script whether it shows the same as the first on a page, however
often the visitor clicks. The answer has to be yes for a file whose name begins with `same`, and no for the others. `lake exe minify-check page <script.js> <other.js>…` does the same
on the page that prints.

`lake exe minify-check work <script.js> <other.js>…` counts the steps of the machine on the page with a button, until it waits and for each click. The answer has to be that a file does at
most an eighth more than the first script when its name begins with `light`, and not for the others (spec 040 FR6).

`lake exe minify-check browser <file.js>…` asks whether the run of each script stops, as it has to where a browser may have something that the page doesn't know (spec 010 FR9).

`lake exe minify-check engines [--long] <known.md> <folder> <prelude.js>` holds the page that prints against what real engines print for lean-web's collection of programs: the folder
is `tests/profiles` of lean-web, and the prelude `crates/differential/src/prelude.js`. The page has to say what the engine says, or stop, but for the ones in the table of a file
(`tests/engines.md`).

`lake exe minify-check names <data.json>` prints `lean/Minify/Run/Names.lean`, which says what browsers have that the pages don't: `data.json` is that of the npm package
`@mdn/browser-compat-data`.
-/

open Minify Facts.Syntax
open Facts (Source)

/-- The size of a source in UTF-8. -/
def bytes (src : Source) : Nat := (Source.toText src).utf8ByteSize

/-- Print a file's tokens and check them. -/
def checkFile (path : String) : IO Bool := do
  let src := Source.ofString (← IO.FS.readFile path)
  let t0 ← IO.monoMsNow
  match ← IO.lazyPure fun _ => parseScript src with
  | .error e =>
    IO.println s!"{path}: not a script: {reprStr e}"
    return false
  | .ok tree =>
    let t1 ← IO.monoMsNow
    let out ← IO.lazyPure fun _ => printTokens src tree
    let t2 ← IO.monoMsNow
    let same ← IO.lazyPure fun _ => checkAgainst src tree out
    let t3 ← IO.monoMsNow
    unless same do
      IO.FS.writeFile (path ++ ".bad.js") (Source.toText out)
    let verdict := if same then "same tree" else "ANOTHER TREE"
    IO.println s!"{path}: {bytes src} -> {bytes out} bytes, {verdict} (parse {t1 - t0} ms, print {t2 - t1} ms, check {t3 - t2} ms)"
    return same

/-- Reads a file into the view, prints that, and compares the tree of what was printed with the file's, and the two views. A file that is no script is read as a module.
`none` when it is neither, or has an early error of its names. -/
def checkView (path : String) : IO (Option Bool) := do
  let src := Source.ofString (← IO.FS.readFile path)
  let t0 ← IO.monoMsNow
  let parse : Source → Except String Ecma.ParseNode := fun s => match parseScript s with
    | .ok t => .ok t
    | .error e => match parseModule s with
      | .ok t => .ok t
      | .error _ => .error (reprStr e)
  match ← IO.lazyPure fun _ => parse src with
  | .error e =>
    IO.println s!"{path}: neither a script nor a module: {e}"
    return none
  | .ok tree =>
    let t1 ← IO.monoMsNow
    match ← IO.lazyPure fun _ => viewOf src tree with
    | .error e =>
      let isProgram := !e.startsWith "no program"
      IO.println s!"{path}: {if isProgram then "NO VIEW: " else ""}{e}"
      return if isProgram then some false else none
    | .ok view =>
      let t2 ← IO.monoMsNow
      let out ← IO.lazyPure fun _ => print view
      let t3 ← IO.monoMsNow
      let problem ← IO.lazyPure fun _ => match parse out with
        | .error e => some s!"what is printed doesn't parse: {e}"
        | .ok tree' => match differenceIn src tree out tree' with
          | some d => some s!"another tree: {d}"
          | none => match viewOf out tree' with
            | .error e => some s!"no view of what is printed: {e}"
            | .ok view' => if view == view' then none else some "another view"
      if let some p := problem then
        IO.FS.writeFile (path ++ ".bad.js") (Source.toText out)
        IO.println s!"{path}: WRONG: {p}"
        return false
      IO.println s!"{path}: {bytes src} -> {bytes out} bytes, same tree (parse {t1 - t0} ms, read {t2 - t1} ms, print {t3 - t2} ms)"
      return true

/-- Prints random views and reads them again. -/
def checkTrees (n : Nat) : IO UInt32 := do
  let wrong (i : Nat) : Option String :=
    let view := Random.script i
    let out := print view
    let problem := match parseScript out with
      | .error e => some s!"doesn't parse: {reprStr e}"
      | .ok t => match viewOf out t with
        | .error e => some e
        | .ok view' => if view == view' then none else some s!"another view: {Source.toText (print view')}"
    problem.map fun p => s!"{i}: {Source.toText out}\n  {p}"
  let size := 500
  let tasks := (List.range (n / size + 1)).map fun k => Task.spawn fun _ => (List.range' (k * size) (min size (n - k * size))).filterMap wrong
  let all := (tasks.map Task.get).flatten
  for w in all.take 10 do IO.println w
  IO.println s!"{n} trees, {all.length} wrong"
  return if all.isEmpty then 0 else 1

/-- Runs a script with the quick evaluator of the search and with the machine, and compares what they show. `none` when one of them doesn't say. -/
def checkQuick (path : String) : IO (Option Bool) := do
  let src := Source.ofString (← IO.FS.readFile path)
  let some (_, view) := Search.viewOfSource src | IO.println s!"{path}: no script"; return none
  let quick ← IO.lazyPure fun _ => Search.Quick.run .print 20000000 view
  let isDone := match quick.ending with
    | .normal | .threw _ => true
    | _ => false
  unless isDone do
    IO.println s!"{path}: the evaluator says {reprStr quick.ending}"
    return none
  let shown ← IO.lazyPure fun _ => Page.result budget src .v8
  let some shown := shown | IO.println s!"{path}: the machine comes to no end"; return none
  if Search.entriesOf (some shown) == some quick.shown.toList then
    IO.println s!"{path}: the same {quick.shown.size} lines, {quick.used} steps"
    return some true
  else
    IO.println s!"{path}: WRONG: the evaluator shows something else"
    return some false

/-- What the check says of a script in one engine, beside the first one. -/
def answerOf (l : Pages.Loaded) (out : Source) : Bool × String := match l.compare out with
  | .ok n => (true, s!"the same in {n} states")
  | .error (.different what) => (false, s!"another {what}")
  | .error (.stopped why) => (false, s!"no certificate: {why}")

/-- Compare scripts with the first one, in the engine of each browser. -/
def checkClicks (page : Pages) (first : String) (others : List String) : IO UInt32 := do
  let loaded := page.loadAll (Source.ofString (← IO.FS.readFile first))
  let mut bad := 0
  for path in others do
    let out := Source.ofString (← IO.FS.readFile path)
    let expected := ((path.splitOn "/").getLastD path).startsWith "same"
    let answers ← (loaded.map fun l => Task.spawn fun _ => answerOf l out).mapM fun t => IO.wait t
    let right := answers.all fun a => a.1 == expected
    unless right do bad := bad + 1
    let verdict := if right then "" else "WRONG: "
    IO.println s!"{verdict}{path}: {", ".intercalate (answers.map (·.2))}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

/-- Compare the work of scripts with that of the first one. -/
def checkWork (first : String) (others : List String) : IO UInt32 := do
  let src := Source.ofString (← IO.FS.readFile first)
  let steps := Click.pages.stepsOf budget (Search.eventsFor Click.pages.quick src)
  let given := steps src
  IO.println s!"{first}: {given.headD 0} steps, then {given.drop 1}"
  let mut bad := 0
  for path in others do
    let out := Source.ofString (← IO.FS.readFile path)
    let taken ← IO.lazyPure fun _ => steps out
    let isLight := ({} : Search.Work).allows (.pure given) (.pure taken)
    let isRight := isLight == ((path.splitOn "/").getLastD path).startsWith "light"
    unless isRight do bad := bad + 1
    IO.println s!"{if isRight then "" else "WRONG: "}{path}: {taken.headD 0} steps, then {taken.drop 1}{if isLight then "" else ", too many"}"
  return if bad == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | "text" :: files =>
    let mut bad := 0
    for path in files do
      unless ← checkFile path do
        bad := bad + 1
      (← IO.getStdout).flush
    return if bad == 0 then 0 else 1
  | "view" :: files =>
    let mut bad := 0
    let mut others := 0
    for path in files do
      match ← checkView path with
      | some true => pure ()
      | some false => bad := bad + 1
      | none => others := others + 1
      (← IO.getStdout).flush
    IO.println s!"{files.length} files: {files.length - others - bad} the same, {bad} wrong, {others} no program"
    return if bad == 0 then 0 else 1
  | "quick" :: files =>
    let answers ← files.mapM checkQuick
    let count (a : Option Bool) : Nat := answers.countP (· == a)
    IO.println s!"{files.length} files: {count (some true)} the same, {count (some false)} wrong, {count none} not known"
    return if count (some false) == 0 then 0 else 1
  | ["trees", n] => checkTrees (n.toNat?.getD 1000)
  | "work" :: first :: others => checkWork first others
  | "browser" :: files => Engines.checkBrowser budget files
  | ["names", data] => Names.write data
  | "page" :: first :: others => Engines.checkPage budget first others
  | ["engines", table, folder, prelude] => Engines.check table folder prelude budget false
  | ["engines", "--long", table, folder, prelude] => Engines.check table folder prelude budget true
  | "click" :: "--page" :: "dom" :: first :: others => checkClicks Dom.pages first others
  | "click" :: "--page" :: "button" :: first :: others | "click" :: first :: others => checkClicks Click.pages first others
  | _ =>
    IO.eprintln <| "usage: minify-check text <file.js>…\n       minify-check view <file.js>…\n       minify-check quick <file.js>…\n       minify-check trees <how many>\n" ++
      "       minify-check click [--page button|dom] <script.js> <other.js>…\n       minify-check page <script.js> <other.js>…\n       minify-check work <script.js> <other.js>…\n" ++
      "       minify-check browser <file.js>…\n" ++
      "       minify-check engines [--long] <known.md> <folder> <prelude.js>\n       minify-check names <data.json>"
    return 2
