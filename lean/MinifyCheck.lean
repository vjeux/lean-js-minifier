import Minify.Syntax.Check
import Minify.Syntax.PrintTokens

/-!
# Checks

`lake exe minify-check text <file.js>…` prints the tokens of each file with the shortest separators and
runs the check of spec 050 FR7 on the result. That is what transformation T1 (spec 040 FR2) will do; it
has no theorem yet, so the minifier doesn't use it. For each file it says how many bytes the output has
and whether its tree is the input's. An output with another tree is written beside the file.
-/

open Minify Minify.Syntax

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

def main (args : List String) : IO UInt32 := do
  match args with
  | "text" :: files =>
    let mut bad := 0
    for path in files do
      unless ← checkFile path do
        bad := bad + 1
      (← IO.getStdout).flush
    return if bad == 0 then 0 else 1
  | _ =>
    IO.eprintln "usage: minify-check text <file.js>…"
    return 2
