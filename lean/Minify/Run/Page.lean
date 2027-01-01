import Facts.Source
import Minify.Run.Errors
import Minify.Run.Same
import Run.Test262

/-!
# A page that only prints

The host that the first theorem is about (spec 010 FR2): lean-web's test host, with one algorithm more, which does what lean-web's runner does around
a script. It makes a realm, runs the script in it, reports what the script threw, and runs the jobs that are left. The script has all of
ECMA-262 with Annex B, and `print`; what it prints and what it throws is what can be seen.

This is no browser. What a browser has and this page hasn't stops the run (spec 010 FR9), and so does what an engine may have beside the standard (`BuiltIns`). The clock and random
numbers are choices of the run.
-/

namespace Minify.Page

open Ecma Ecma.Machine Ecma.Notation
open BuiltIns (completing v)
open Facts (Source)
open Host.Test (undef)

/-! ## What this page doesn't know

A browser has much that this page has not. Where a script asks for it, the run stops, so the check says no: a script and a shorter one that both
fail for lack of a `document` are not the same (spec 010 FR9). -/

/-- An internal method that stops when a condition holds, and does what an ordinary object does otherwise. -/
def guarded (id method : Name) (params : List Name) (when_ : Cond) : Alg :=
  { Host.Test.operation id (n%"O" :: params) [
      .if_ 1 when_ [stop 0x0101] [],
      .return_ 2 (.call method (.var n%"O" :: params.map .var))] with completion := true }

/-- "There is no such property here or in the prototypes." -/
def missing : Cond := .not (.is (.returnIfAbrupt (.call n%"OrdinaryHasProperty" [.var n%"O", .var n%"P"])) (.lit (.bool true)))

/-- The name of a global that a script declares with `var` or `function` is looked up as an own property first. Those that HTML gives a window are not
known here. Any other name that the page doesn't have stops the run when it is read. -/
def windowNames : List Utf16 := [
  u%"alert", u%"atob", u%"blur", u%"btoa", u%"captureEvents", u%"clearInterval", u%"clearTimeout", u%"clientInformation", u%"close",
  u%"closed", u%"confirm", u%"createImageBitmap", u%"crossOriginIsolated", u%"customElements", u%"document", u%"external", u%"focus",
  u%"frameElement", u%"frames", u%"history", u%"isSecureContext", u%"length", u%"location", u%"locationbar", u%"menubar", u%"name",
  u%"navigation", u%"navigator", u%"onabort", u%"onafterprint", u%"onauxclick", u%"onbeforeinput", u%"onbeforematch", u%"onbeforeprint",
  u%"onbeforetoggle", u%"onbeforeunload", u%"onblur", u%"oncancel", u%"oncanplay", u%"oncanplaythrough", u%"onchange", u%"onclick",
  u%"onclose", u%"oncommand", u%"oncontextlost", u%"oncontextmenu", u%"oncontextrestored", u%"oncopy", u%"oncuechange", u%"oncut",
  u%"ondblclick", u%"ondrag", u%"ondragend", u%"ondragenter", u%"ondragleave", u%"ondragover", u%"ondragstart", u%"ondrop",
  u%"ondurationchange", u%"onemptied", u%"onended", u%"onerror", u%"onfocus", u%"onformdata", u%"onhashchange", u%"oninput", u%"oninvalid",
  u%"onkeydown", u%"onkeypress", u%"onkeyup", u%"onlanguagechange", u%"onload", u%"onloadeddata", u%"onloadedmetadata", u%"onloadstart",
  u%"onmessage", u%"onmessageerror", u%"onmousedown", u%"onmouseenter", u%"onmouseleave", u%"onmousemove", u%"onmouseout", u%"onmouseover",
  u%"onmouseup", u%"onoffline", u%"ononline", u%"onpagehide", u%"onpagereveal", u%"onpageshow", u%"onpageswap", u%"onpaste", u%"onpause",
  u%"onplay", u%"onplaying", u%"onpopstate", u%"onprogress", u%"onratechange", u%"onrejectionhandled", u%"onreset", u%"onresize", u%"onscroll",
  u%"onscrollend", u%"onsecuritypolicyviolation", u%"onseeked", u%"onseeking", u%"onselect", u%"onslotchange", u%"onstalled", u%"onstorage",
  u%"onsubmit", u%"onsuspend", u%"ontimeupdate", u%"ontoggle", u%"onunhandledrejection", u%"onunload", u%"onvolumechange", u%"onwaiting",
  u%"onwebkitanimationend", u%"onwebkitanimationiteration", u%"onwebkitanimationstart", u%"onwebkittransitionend", u%"onwheel", u%"open",
  u%"opener", u%"origin", u%"originAgentCluster", u%"parent", u%"personalbar", u%"postMessage", u%"print", u%"prompt", u%"queueMicrotask",
  u%"releaseEvents", u%"reportError", u%"scrollbars", u%"self", u%"setInterval", u%"setTimeout", u%"status", u%"statusbar", u%"stop",
  u%"structuredClone", u%"toolbar", u%"top", u%"window"]

/-- What a window inherits in a browser, and its prototype: the names of Web IDL on `Window.prototype` and `EventTarget.prototype`. -/
def inheritedNames : List Utf16 :=
  [u%"constructor", u%"addEventListener", u%"removeEventListener", u%"dispatchEvent", u%"when", u%"TEMPORARY", u%"PERSISTENT", u%"__proto__"]

/-- [[Set]] of the global object. In a browser it inherits from `Window.prototype`, from the object that has the elements with an `id` by their names, from `EventTarget.prototype` and
from `Object.prototype`. By any name but those that are known there, an assignment makes a property of the global object's own, as in an ordinary one. It does so as well where an element
has that name: such a property can be written, and the value goes to the object that was asked. Only who reads it before has to be stopped. -/
def setOfTheGlobal : Alg := completing n%"Page.GlobalSet" [n%"O", n%"P", n%"V", n%"Receiver"] [
  .let_ 1 n%"own" (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"]),
  .if_ 2 (.not (.is (v n%"own") undef)) [
    .return_ 0x0201 (.returnIfAbrupt (.call n%"OrdinarySetWithOwnDescriptor" [v n%"O", v n%"P", v n%"V", v n%"Receiver", v n%"own"]))] [],
  .if_ 3 (.or [.is (v n%"P") (.lit (.symbol n%"Symbol.toStringTag")), isOneOf n%"P" (inheritedNames ++ windowNames)]) [stop 0x0301] [],
  .return_ 4 (.returnIfAbrupt (.internalMethod (.field (v n%"O") n%"Prototype") n%"Set" [v n%"P", v n%"V", v n%"Receiver"]))]

def notOwn : Cond := .is (.call n%"OrdinaryGetOwnProperty" [.var n%"O", .var n%"P"]) (.lit .undefined)

def always : Cond := .is (.lit (.bool true)) (.lit (.bool true))

/-- The internal methods of the global object. -/
def globalMethods : List (Name × Alg) := [
  (n%"HasProperty", guarded n%"Page.GlobalHasProperty" n%"OrdinaryHasProperty" [n%"P"] missing),
  (n%"Get", guarded n%"Page.GlobalGet" n%"OrdinaryGet" [n%"P", n%"Receiver"] missing),
  (n%"GetOwnProperty", guarded n%"Page.GlobalGetOwnProperty" n%"OrdinaryGetOwnProperty" [n%"P"] (.and [notOwn, isOneOf n%"P" windowNames])),
  (n%"OwnPropertyKeys", guarded n%"Page.GlobalOwnPropertyKeys" n%"OrdinaryOwnPropertyKeys" [] always),
  (n%"GetPrototypeOf", guarded n%"Page.GlobalGetPrototypeOf" n%"OrdinaryGetPrototypeOf" [] always),
  (n%"Set", setOfTheGlobal),
  (n%"SetPrototypeOf", guarded n%"Page.GlobalSetPrototypeOf" n%"OrdinarySetPrototypeOf" [n%"V"] always)]

/-- What depends on where the visitor is: the time zone, and the language. -/
def ofTheVisitor : List Name := [n%"SystemTimeZoneIdentifier", n%"%Array.prototype.toLocaleString%", n%"%BigInt.prototype.toLocaleString%",
  n%"%Date.prototype.toLocaleDateString%", n%"%Date.prototype.toLocaleString%", n%"%Date.prototype.toLocaleTimeString%",
  n%"%Number.prototype.toLocaleString%", n%"%String.prototype.localeCompare%", n%"%String.prototype.toLocaleLowerCase%",
  n%"%String.prototype.toLocaleUpperCase%", n%"%TypedArray.prototype.toLocaleString%"]

/-- `Page.Main ( _sourceText_ )`: a page loads its script. One that has an error here can have the syntax of a later edition. -/
def mainAlg : Alg := Host.Test.operation n%"Page.Main" [n%"sourceText"] ([
  .let_ 1 n%"context" (.mustBeNormal (.call n%"TestHost.NewRealm" [])),
  .let_ 0x11 n%"realm" (.field (.var n%"context") n%"Realm"),
  .let_ 0x12 n%"global" (.field (.var n%"realm") n%"GlobalObject"),
  .perform 0x13 (.mustBeNormal (.internalMethod (.var n%"global") n%"Delete" [.lit (.string u%"$262")]))] ++
  BuiltIns.setMethods 0x14 (.var n%"global") globalMethods ++ [
  .perform 0x15 (.call n%"BuiltIns.Guard" [.var n%"realm"]),
  startsTheList 0x16,
  .let_ 2 n%"result" (.call n%"TestHost.RunScript" [.var n%"context", .var n%"sourceText", .lit .undefined]),
  .if_ 3 (.isA (.var n%"result") (.kind .list)) [stop 0x0301] [
    .if_ 0x0302 (.isA (.var n%"result") (.completion .abrupt .any)) [
      reports 0x030201 (.field (.var n%"result") n%"Value")] []],
  .perform 4 (.call n%"TestHost.RunTasks" []),
  notifies 5,
  .return_ 6 (.lit (.enum n%"unused"))])

/-- The test host with that algorithm. -/
def host : Notation.Program :=
  { Host.Test.program with
    algs := .ofEntries (Host.Test.program.algs.toList ++ ((mainAlg :: dontKnow :: globalMethods.map (·.2) ++ BuiltIns.algs ++ console.algs).map fun a => (a.id, a)))
    fills := Host.Test.program.fills ++ [tracker] }

/-- ES2026 with Annex B and the host, ready to run. -/
def program (p : EcmaEngine.Profile) : Machine.Program :=
  let es := BuiltIns.asFarAsKnown ((Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program).leave ofTheVisitor)
  match Run.Test262.withHost es EcmaParse.Es2026.AnnexB.edition.ops host with
  | .ok P => P
  | .error _ => { parser := EcmaParse.Es2026.AnnexB.edition.ops }

/-- What the implementation answers where the standard leaves it a choice. -/
abbrev M (p : EcmaEngine.Profile) : Model := Run.Test262.M p

/-- What the host does. -/
abbrev H (p : EcmaEngine.Profile) : HostOps (M p) := (Host.Test.environment (M p)).toOps

/-- A page that loads the script `src`. Where the page can't even start, nothing runs. -/
def start (p : EcmaEngine.Profile) (P : Machine.Program) (src : Source) : Config (M p) (H p) :=
  match Machine.start P (H p) n%"Page.Main" [.text ((M p).strOfUnits src)] {} with
  | .ok c => c
  | .error _ => ⟨[], [], 0, (M p).empty, {}, 0⟩

/-- The page as a script run. The clock starts when the page does. -/
def page (p : EcmaEngine.Profile) (P : Machine.Program := program p) : ScriptRun (M p) where
  P := P
  H := H p
  start := start p P
  observe c := Host.Observation.ofLedger c.host.ledger "" .completed

/-- The engines of browsers. -/
def browsers : List EcmaEngine.Profile := [.v8, .spidermonkey, .javascriptcore]

/-- Two scripts can stand for each other on this page: in each of the browsers' engines and for every list of choices they behave the same, and no run of
either ends because this model gives up. So a script that asks for what the page doesn't know is the same as no script, not even as itself (spec 010 FR9). -/
def Same (src out : Source) : Prop :=
  ∀ p ∈ browsers, (page p).Interchangeable ((page p).start src) ((page p).start out)

theorem Same.symm {a b : Source} (h : Same a b) : Same b a := fun p hp => (h p hp).symm
theorem Same.trans {a b c : Source} (h : Same a b) (h' : Same b c) : Same a c := fun p hp => (h p hp).trans (h' p hp)

/-! ## The check -/

/-- What a script shows in one engine, when it runs to its end within the budget and asks for no choice. -/
def result (budget : Nat) (src : Source) (p : EcmaEngine.Profile) : Option Shown :=
  let S := page p
  S.finish budget (S.start src)

/-- The same for the engine of each browser, side by side. -/
def results (budget : Nat) (src : Source) : List (Option Shown) :=
  (browsers.map fun p => Task.spawn fun _ => result budget src p).map Task.get

/-- Whether two runs both ended and show the same. -/
def isSame : Option Shown → Option Shown → Bool
  | some a, some b => decide (a = b)
  | _, _ => false

/-- Whether that is so in each engine. -/
def agree : List (Option Shown) → List (Option Shown) → Bool
  | [], [] => true
  | a :: as, b :: bs => isSame a b && agree as bs
  | _, _ => false

theorem results_eq (budget : Nat) (src : Source) : results budget src = browsers.map (result budget src) := by
  unfold results
  rw [List.map_map]
  rfl

theorem agree_map {f g : EcmaEngine.Profile → Option Shown} : ∀ {ps : List EcmaEngine.Profile}, agree (ps.map f) (ps.map g) = true →
    ∀ p ∈ ps, isSame (f p) (g p) = true
  | [], _, _, hp => by cases hp
  | q :: ps, h, p, hp => by
    simp only [List.map_cons, agree, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact agree_map h.2 p hp

/-- spec 030 FR12: a script whose runs agree with those of another one behaves as that one does. -/
theorem check_sound {budget : Nat} {src out : Source} (h : agree (results budget src) (results budget out) = true) : Same src out := by
  intro p hp
  rw [results_eq, results_eq] at h
  refine ScriptRun.sameRun_sound (budget := budget) ?_
  have := agree_map h p hp
  unfold isSame at this
  unfold ScriptRun.sameRun
  split at this
  · next a b ha hb =>
    rw [show (page p).finish budget ((page p).start src) = some a from ha, show (page p).finish budget ((page p).start out) = some b from hb]
    exact this
  · cases this

end Minify.Page
