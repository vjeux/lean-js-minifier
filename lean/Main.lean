import Minify.Click
import Minify.Dom

/-!
# The command line (spec 050 FR8)

`lake exe lean-js-minifier <input.js> [-o <output.js>] [--page print|button|dom] [--any-work] [--report]`
-/

open Minify
open Facts (Source)

def usage : String :=
  "usage: lean-js-minifier <input.js> [-o <output.js>] [--page print|button|dom] [--any-work] [--report]\n" ++
  "Prints a script that shows what the input shows, as short as it finds one. The page is\n" ++
  "  print   ECMA-262 and `print`, without a document or events (when nothing is said)\n" ++
  "  button  ECMA-262, `document.getElementById(\"button\")`, its `addEventListener(\"click\", …)` and `textContent = …`,\n" ++
  "          and a visitor who clicks as often as they like\n" ++
  "  dom     ECMA-262 and the DOM, a document with an element in it that has the id \"button\", and a visitor who\n" ++
  "          clicks any element as often as they like\n" ++
  "A script that asks for anything else comes out as it is.\n" ++
  "The output takes at most an eighth more steps than the input, until the page ends or waits, and for each click.\n" ++
  "  --any-work   as short as possible, however much more the output does\n"

structure Options where
  input : Option String := none
  output : Option String := none
  minify : Source → Search.Work → Source := (Minify.minify · ·)
  work : Search.Work := {}
  report : Bool := false

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "-o" :: path :: rest, o => parseArgs rest { o with output := some path }
  | "--page" :: "print" :: rest, o => parseArgs rest { o with minify := (Minify.minify · ·) }
  | "--page" :: "button" :: rest, o => parseArgs rest { o with minify := (Click.minify · ·) }
  | "--page" :: "dom" :: rest, o => parseArgs rest { o with minify := (Dom.minify · ·) }
  | "--any-work" :: rest, o => parseArgs rest { o with work := { eighths := none } }
  | "--report" :: rest, o => parseArgs rest { o with report := true }
  | "--help" :: _, _ => .error usage
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"unknown option {arg}\n{usage}"
    else match o.input with
      | none => parseArgs rest { o with input := some arg }
      | some _ => .error s!"one input only\n{usage}"

def run (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e => IO.eprint e; return 2
  | .ok o =>
    let some input := o.input | IO.eprint usage; return 2
    let given ← IO.FS.readFile input
    let src := Source.ofString given
    let t0 ← IO.monoMsNow
    let out ← IO.lazyPure fun _ => o.minify src o.work
    let t1 ← IO.monoMsNow
    -- The theorem is about code units: a text that doesn't read back as those isn't written.
    let text := Source.toText out
    let text := if Source.ofString text == out then text else given
    match o.output with
    | some path => IO.FS.writeFile path text
    | none => IO.print text
    if o.report then
      IO.eprintln s!"{src.length} code units in, {out.length} out, {t1 - t0} ms"
    return 0

/-- The program ends as soon as it has its answer. A search can have tasks left that nobody waits for, and Lean's runtime would wait for them when `main` returns, sometimes for ever. -/
def main (args : List String) : IO UInt32 := do
  let code ← run args
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit code.toUInt8
