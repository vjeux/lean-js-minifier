import Minify.Minify

/-!
# The command line (spec 050 FR8)

`lake exe lean-js-minifier <input.js> [-o <output.js>] [--report]`
-/

open Minify

def usage : String :=
  "usage: lean-js-minifier <input.js> [-o <output.js>] [--report]\n" ++
  "Prints a script that shows what the input shows, as short as it finds one. What comes in is a script for a page that\n" ++
  "only prints: ECMA-262 and `print`, without a document or events. Any other script comes out as it is.\n"

structure Options where
  input : Option String := none
  output : Option String := none
  report : Bool := false

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "-o" :: path :: rest, o => parseArgs rest { o with output := some path }
  | "--report" :: rest, o => parseArgs rest { o with report := true }
  | "--help" :: _, _ => .error usage
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"unknown option {arg}\n{usage}"
    else match o.input with
      | none => parseArgs rest { o with input := some arg }
      | some _ => .error s!"one input only\n{usage}"

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e => IO.eprint e; return 2
  | .ok o =>
    let some input := o.input | IO.eprint usage; return 2
    let given ← IO.FS.readFile input
    let src := Source.ofString given
    let t0 ← IO.monoMsNow
    let out ← IO.lazyPure fun _ => minify src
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
