import Minify.Run.Page

/-!
# What the page's theorem is about

`Page.program` is an empty program where the host can't be linked with the standard, and on such a page every script would behave like every other.
These say that it isn't so.
-/

namespace Minify.Page

open Ecma

/-- Each browser's page has the algorithm that loads a script, and the standard's own that runs one. -/
theorem the_page_is_there : browsers.all (fun p =>
    ((program p).def? n%"Page.Main").isSome && ((program p).def? n%"ScriptEvaluation").isSome) = true := by
  decide +kernel

end Minify.Page
