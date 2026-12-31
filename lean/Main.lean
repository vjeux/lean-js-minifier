import Minify.Minify

/-!
# The command line (spec 050 FR8)

`lake exe lean-js-minifier <input.js> [-o <output.js>] [--report]`
-/

open Minify

def usage : String :=
  "usage: lean-js-minifier <input.js> [-o <output.js>] [--report]\n" ++
  "At milestone M0 there is no pass with a proof yet, so the output is the input.\n"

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
    let src := Source.ofString (← IO.FS.readFile input)
    let t0 ← IO.monoMsNow
    let out ← IO.lazyPure fun _ => minify src
    let t1 ← IO.monoMsNow
    let text := Source.toText out
    match o.output with
    | some path => IO.FS.writeFile path text
    | none => IO.print text
    if o.report then
      IO.eprintln s!"{src.length} code units in, {out.length} out, {t1 - t0} ms; passes: {passes.map (·.name)}"
    return 0
