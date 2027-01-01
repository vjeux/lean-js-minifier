import Executable.Page

/-!
# The command line

`lake exe page-to-executable <script.js> <executable>`: see `Executable.make_correct`.
-/

open Facts

def main (args : List String) : IO UInt32 := do
  let [input, output] := args | IO.eprintln "usage: page-to-executable <script.js> <executable>\nRuns a script that prints a page, and writes a Linux executable that writes the same bytes."; return 2
  match Executable.make (Source.ofString (← IO.FS.readFile input)) with
  | none =>
    IO.eprintln s!"{input}: no executable: in some engine the script doesn't end, shows something else than text on standard output, or writes other bytes than in the others"
    IO.Process.exit 1
  | some (file, bytes) =>
    IO.FS.writeBinFile output ⟨file.toArray.map fun b => b.toNat.toUInt8⟩
    IO.setAccessRights output { user := { read := true, write := true, execution := true }, group := { read := true, execution := true }, other := { read := true, execution := true } }
    IO.println s!"{output}: {file.length} bytes, which write {bytes.length}"
    (← IO.getStdout).flush
    IO.Process.exit 0
