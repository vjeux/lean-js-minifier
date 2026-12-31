import Minify.Click
import Minify.Syntax.Check
import Minify.Syntax.PrintTokens

/-!
# Checks

`lake exe minify-check text <file.js>…` prints the tokens of each file with the shortest separators and
runs the check of spec 050 FR7 on the result. That is what transformation T1 (spec 040 FR2) will do; it
has no theorem yet, so the minifier doesn't use it. For each file it says how many bytes the output has
and whether its tree is the input's. An output with another tree is written beside the file.

`lake exe minify-check click <script.js> <other.js>…` asks for each other script whether it shows the same as the first on the page with a button, however
often the visitor clicks. The answer has to be yes for a file whose name begins with `same`, and no for the others.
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

/-- What the check says of two scripts in one engine. -/
def compare (src out : Source) (p : EcmaEngine.Profile) : Bool × String :=
  let P := (Click.program p).plain
  let c := Click.start p P src
  let d := Click.start p P out
  match Search.certify P budget Click.mostClicks c d with
  | some cert => match Click.verify P budget c d cert with
    | true => (true, s!"the same in {cert.places.size} states")
    | false => (false, s!"not the same in {cert.places.size} states")
  | none => (false, "no certificate")

/-- Compare scripts with the first one, in the engine of each browser. -/
def checkClicks (first : String) (others : List String) : IO UInt32 := do
  let src := Source.ofString (← IO.FS.readFile first)
  let mut bad := 0
  for path in others do
    let out := Source.ofString (← IO.FS.readFile path)
    let expected := ((path.splitOn "/").getLastD path).startsWith "same"
    let answers ← (Page.browsers.map fun p => Task.spawn fun _ => compare src out p).mapM fun t => IO.wait t
    let right := answers.all fun a => a.1 == expected
    unless right do bad := bad + 1
    let verdict := if right then "" else "WRONG: "
    IO.println s!"{verdict}{path}: {", ".intercalate (answers.map (·.2))}"
    (← IO.getStdout).flush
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
  | "click" :: first :: others => checkClicks first others
  | _ =>
    IO.eprintln "usage: minify-check text <file.js>…\n       minify-check click <script.js> <other.js>…"
    return 2
