import Minify.Semantics.Equivalent

/-!
# The minifier and its theorem

`Minify.minify` and `Minify.minify_correct` (spec 001 FR2). The pipeline is a list of guarded passes
(spec 040 FR1), and a pass goes into it only with its theorem (spec 002 FR3).

At milestone M0 the list is empty: `minify` returns its input, and the theorem says no more than that a
source is equivalent to itself. `Equivalent` gets the host contract with M1, before the first pass.
-/

namespace Minify

/-- A pass of the pipeline: a function on sources with its theorem. -/
structure Pass where
  name : String
  run : Source → Source
  correct : ∀ src, Equivalent src (run src)

/-- The passes, in order. Each needs its theorem of spec 040 FR1 to be here. -/
def passes : List Pass := []

/-- Run the passes one after the other. -/
def runPasses : List Pass → Source → Source
  | [], src => src
  | p :: ps, src => runPasses ps (p.run src)

theorem runPasses_correct : ∀ (ps : List Pass) (src : Source), Equivalent src (runPasses ps src)
  | [], src => Equivalent.refl src
  | p :: ps, src => (p.correct src).trans (runPasses_correct ps (p.run src))

/-- The minifier. -/
def minify (src : Source) : Source := runPasses passes src

/-- spec 001 FR2: the output of the minifier behaves as its input does. -/
theorem minify_correct (src : Source) : Equivalent src (minify src) :=
  runPasses_correct passes src

end Minify
