import Executable.Page
import Executable.Greeting

/-!
# The command line

- `lake exe page-to-executable <script.js> <executable>`: a page whose data is known. See `Executable.make_correct`.
- `lake exe page-to-executable --around <before> <behind> <executable>`: a page with a text in it that the executable reads from standard input. See `Executable.makeAround_correct`.
-/

open Facts

def usage : String := "usage: page-to-executable <script.js> <executable>
  Runs a script that prints a page, and makes a Linux executable that writes the same bytes.
or: page-to-executable --around <before> <behind> <executable>
  Makes one that reads a text from standard input, and writes the first file, the text as React escapes it, and the second file."

def save (output : String) (file : List X86.Byte) : IO Unit := do
  IO.FS.writeBinFile output ⟨file.toArray.map fun b => b.toNat.toUInt8⟩
  IO.setAccessRights output { user := { read := true, write := true, execution := true }, group := { read := true, execution := true }, other := { read := true, execution := true } }

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--around", before, behind, output] =>
    match Executable.makeAround (← IO.FS.readBinFile before).data.toList (← IO.FS.readBinFile behind).data.toList with
    | none =>
      IO.eprintln s!"{output}: no executable: the two files have more than 1 MB"
      IO.Process.exit 1
    | some file =>
      save output file
      IO.println s!"{output}: {file.length} bytes"
      (← IO.getStdout).flush
      IO.Process.exit 0
  | [input, output] =>
    match Executable.make (Source.ofString (← IO.FS.readFile input)) with
    | none =>
      IO.eprintln s!"{input}: no executable: in some engine the script doesn't end, shows something else than text on standard output, or writes other bytes than in the others"
      IO.Process.exit 1
    | some (file, bytes) =>
      save output file
      IO.println s!"{output}: {file.length} bytes, which write {bytes.length}"
      (← IO.getStdout).flush
      IO.Process.exit 0
  | _ =>
    IO.eprintln usage
    return 2
