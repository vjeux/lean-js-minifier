import Facts.Source
import Minify.Run.Errors
import Minify.Run.Names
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

A browser has much that this page has not. Where a script asks for it, the run stops, so the check says no: a script and a shorter one that both fail for lack of a `document` are not the
same (spec 010 FR9).

`Names.ofTheGlobal` has the names that the global object of a browser has, or inherits. An element with an `id` has a property there, too. Each page says by `Page.MayBeAnElement` whether it
knows of some other name that no element has it. Who reads a name that an element may have gets no answer. But who gives it a value makes a property of the global object's own, whether an
element has that name or not, and nobody can see a difference (`hasName`, `changes`). -/

/-- An internal method that stops when a condition holds, and does what an ordinary object does otherwise. -/
def guarded (id method : Name) (params : List Name) (when_ : Cond) : Alg :=
  { Host.Test.operation id (n%"O" :: params) [
      .if_ 1 when_ [stop 0x0101] [],
      .return_ 2 (.call method (.var n%"O" :: params.map .var))] with completion := true }

/-- Whether a name is one that the global object of a browser has. -/
def globalNames : Name := n%"Page.GlobalNames"
def isOfABrowser (x : Name) : Cond := .pred .isInTable [.lit (.enum globalNames), .var x]

/-- Whether the page can't say that no element has a name. -/
def mayBeAnElement (name : Expr) : Cond := .is (.call n%"Page.MayBeAnElement" [name]) (.lit (.bool true))

/-- “The object has no such property, and neither has it in a browser”, where a table has the names that browsers have there. -/
def isMissingFrom (id table : Name) : Alg := Host.Test.operation id [n%"O", n%"P"] [
  .if_ 1 (.or [.not (.isA (v n%"P") .string), .is (.call n%"BuiltIns.IsInTheChain" [v n%"O", v n%"P"]) (.lit (.bool true)), .pred .isInTable [.lit (.enum table), v n%"P"]]) [
    .return_ 0x0101 (.lit (.bool false))] [],
  .return_ 2 (.lit (.bool true))]

/-- [[HasProperty]] of an object that has less than in a browser: it says what is its own, and what is missing. -/
def hasPropertyUnless (id : Name) (missing : Cond) : Alg := completing id [n%"O", n%"P"] [
  .if_ 1 (.pred .hasOwnProperty [v n%"O", v n%"P"]) [.return_ 0x0101 (.lit (.bool true))] [],
  .if_ 2 missing [.return_ 0x0201 (.lit (.bool false))] [],
  stop 3]

/-- [[Get]] of such an object. -/
def getUnless (id : Name) (missing : Cond) : Alg := completing id [n%"O", n%"P", n%"Receiver"] [
  .if_ 1 (.pred .hasOwnProperty [v n%"O", v n%"P"]) [.return_ 0x0101 (.returnIfAbrupt (.call n%"OrdinaryGet" [v n%"O", v n%"P", v n%"Receiver"]))] [],
  .if_ 2 missing [.return_ 0x0201 undef] [],
  stop 3]

def isMissing : Alg := isMissingFrom n%"Page.IsMissing" globalNames
def missing : Cond := .is (.call n%"Page.IsMissing" [v n%"O", v n%"P"]) (.lit (.bool true))

def hasPropertyOfTheGlobal : Alg := hasPropertyUnless n%"Page.GlobalHasProperty" (.and [missing, .not (mayBeAnElement (v n%"P"))])
def getOfTheGlobal : Alg := getUnless n%"Page.GlobalGet" (.and [missing, .not (mayBeAnElement (v n%"P"))])

/-- What browsers have on an element of any kind. An element of these pages has no interface of HTML's, but it stands for one that has. -/
def namesOfElements : List Utf16 := ((Names.ofInterfaces.filter fun (i, _) => (Name.toString i).endsWith "Element").flatMap fun (_, s) => BuiltIns.namesIn s).eraseDups

/-- The global objects of these pages have this mark, an internal method that nobody calls. -/
def isGlobal : Name := n%"IsGlobal"

/-- The names of the global object that a script can't declare, or of which nobody knows it. What the web's standards give the global object is a property of its own that can be configured
(Web IDL §3.7), but for `window`, `document`, `location` and `top`. So a script can declare a class, a function or a constant with such a name, and never meets what was there. With `var` it
does, and there the run stops. -/
def fixedNames : Name := n%"Page.FixedNames"
def isFixed : Cond := .pred .isInTable [.lit (.enum fixedNames), v n%"P"]

/-- “Is there a variable of that name?”, for a reference. A name that isn't there may still be that of an element. Then nobody knows what is read, but what is written goes to the global
object in any case. So the reference has nothing to resolve to, and who reads it is asked (`changes`). -/
def hasName : Alg := completing n%"Page.HasName" [n%"O", n%"P"] [
  .if_ 1 (.and [.hasInternalMethod (v n%"O") isGlobal, .not (.pred .hasOwnProperty [v n%"O", v n%"P"]), missing]) [.return_ 0x0101 (.lit (.bool false))] [],
  .return_ 2 (.returnIfAbrupt (.call n%"HasProperty" [v n%"O", v n%"P"]))]

/-- The own property that a declaration of a class, a function or a constant finds. -/
def ownToDeclare : Alg := completing n%"Page.OwnToDeclare" [n%"O", n%"P"] [
  .if_ 1 isFixed [.return_ 0x0101 (.returnIfAbrupt (.internalMethod (v n%"O") n%"GetOwnProperty" [v n%"P"]))] [],
  .return_ 2 (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"])]

/-- A function of the script becomes a property of the global object. -/
def defineTheFunction : Alg := completing n%"Page.DefineTheFunction" [n%"O", n%"P", n%"desc"] [
  .if_ 1 (.and [.not isFixed, .is (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"]) undef]) [
    .return_ 0x0101 (.call n%"ValidateAndApplyPropertyDescriptor" [v n%"O", v n%"P", .returnIfAbrupt (.internalMethod (v n%"O") n%"IsExtensible" []), v n%"desc", undef])] [],
  .return_ 2 (.returnIfAbrupt (.call n%"DefinePropertyOrThrow" [v n%"O", v n%"P", v n%"desc"]))]

/-- What the algorithms of the language do for the global object of a browser in the place of some steps. -/
def changesOfDeclarations : List (Name × List BuiltIns.Change) := [
  (n%"HasRestrictedGlobalProperty", [.method n%"GetOwnProperty" ownToDeclare.id]), (n%"CanDeclareGlobalFunction", [.method n%"GetOwnProperty" ownToDeclare.id]),
  (n%"CreateGlobalFunctionBinding", [.method n%"GetOwnProperty" ownToDeclare.id, .call n%"DefinePropertyOrThrow" defineTheFunction.id])]

/-- Before a step that finds nothing by a name, the run stops if it may be that of an element. -/
def asksAt (p : StepPath) (reference : Name) : BuiltIns.Change := .stopsBefore p (mayBeAnElement (.field (.var reference) n%"ReferencedName"))

/-- The same for a page that says by `Page.MayBeAnElement` what it knows of its elements. `GetValue` throws a ReferenceError, and so does strict code that gives a value to such a name. -/
def changes : List (Name × List BuiltIns.Change) := changesOfDeclarations ++ [
  (n%"Object Environment Record.HasBinding", [.call n%"HasProperty" hasName.id]), (n%"GetValue", [asksAt 0x0200 n%"V"]), (n%"PutValue", [asksAt 0x020100 n%"V"])]

def asFarAsKnown (P : Notation.Program) : Notation.Program :=
  let P := BuiltIns.changed changes (BuiltIns.asFarAsKnown P)
  -- `typeof name`, where the reference has nothing to resolve to
  let typeof (c : SdoCase) : SdoCase := { c with alg := (asksAt 0x020100 n%"val").alg c.alg }
  { P with sdos := P.sdos.modify (fun op => { op with rules := op.rules.modify (·.map typeof) n%"UnaryExpression.4" }) n%"Evaluation" }

def algsOfDeclarations : List Alg := [isMissing, hasName, ownToDeclare, defineTheFunction]

def tables : List (Name × List (Lit × Lit)) :=
  (globalNames, BuiltIns.tableOf (BuiltIns.namesIn Names.ofTheGlobal)) :: (fixedNames, BuiltIns.tableOf (BuiltIns.namesIn Names.fixed)) :: BuiltIns.tables

/-- `Page.MayBeAnElement ( _name_ )` of a page that doesn't say which elements it has. -/
def mayBeAnElementHere : Alg := Host.Test.operation n%"Page.MayBeAnElement" [n%"name"] [.return_ 1 (.lit (.bool true))]

/-- What a window inherits in a browser that an ordinary object has, too, with another value or another effect. -/
def inheritedNames : List Utf16 := [u%"constructor", u%"__proto__"]

/-- [[Set]] of the global object. In a browser it inherits from `Window.prototype`, from the object that has the elements with an `id` by their names, from `EventTarget.prototype` and
from `Object.prototype`. By any name but those that are known there, an assignment makes a property of the global object's own, as in an ordinary one. It does so as well where an element
has that name: such a property can be written, and the value goes to the object that was asked. Only who reads it before has to be stopped. -/
def setOfTheGlobal : Alg := completing n%"Page.GlobalSet" [n%"O", n%"P", n%"V", n%"Receiver"] [
  .let_ 1 n%"own" (.call n%"OrdinaryGetOwnProperty" [v n%"O", v n%"P"]),
  .if_ 2 (.not (.is (v n%"own") undef)) [
    .return_ 0x0201 (.returnIfAbrupt (.call n%"OrdinarySetWithOwnDescriptor" [v n%"O", v n%"P", v n%"V", v n%"Receiver", v n%"own"]))] [],
  .if_ 3 (.or [.is (v n%"P") (.lit (.symbol n%"Symbol.toStringTag")), isOneOf n%"P" inheritedNames, isOfABrowser n%"P"]) [stop 0x0301] [],
  .return_ 4 (.returnIfAbrupt (.internalMethod (.field (v n%"O") n%"Prototype") n%"Set" [v n%"P", v n%"V", v n%"Receiver"]))]

def notOwn : Cond := .is (.call n%"OrdinaryGetOwnProperty" [.var n%"O", .var n%"P"]) (.lit .undefined)

def always : Cond := .is (.lit (.bool true)) (.lit (.bool true))

/-- The internal methods of the global object. -/
def globalMethods : List (Name × Alg) := [
  (n%"HasProperty", hasPropertyOfTheGlobal),
  (n%"Get", getOfTheGlobal),
  (n%"GetOwnProperty", guarded n%"Page.GlobalGetOwnProperty" n%"OrdinaryGetOwnProperty" [n%"P"] (.and [notOwn, isOfABrowser n%"P"])),
  (n%"OwnPropertyKeys", guarded n%"Page.GlobalOwnPropertyKeys" n%"OrdinaryOwnPropertyKeys" [] always),
  (n%"GetPrototypeOf", guarded n%"Page.GlobalGetPrototypeOf" n%"OrdinaryGetPrototypeOf" [] always),
  (n%"Set", setOfTheGlobal),
  (n%"SetPrototypeOf", guarded n%"Page.GlobalSetPrototypeOf" n%"OrdinarySetPrototypeOf" [n%"V"] always),
  (isGlobal, dontKnow)]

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

/-- The test host with that algorithm, and with what a page knows of its elements. -/
def hostWith (mayBeAnElement : Alg) : Notation.Program :=
  { Host.Test.program with
    algs := .ofEntries (Host.Test.program.algs.toList ++ ((mainAlg :: dontKnow :: mayBeAnElement :: (globalMethods.filter (·.1 != isGlobal)).map (·.2) ++ BuiltIns.algs ++ algsOfDeclarations ++ console.algs).map fun a => (a.id, a)))
    tables := .ofEntries (Host.Test.program.tables.toList ++ tables)
    fills := Host.Test.program.fills ++ [tracker] }

def host : Notation.Program := hostWith mayBeAnElementHere

/-- ES2026 with Annex B and the host, ready to run. -/
def program (p : EcmaEngine.Profile) : Machine.Program :=
  let es := asFarAsKnown ((Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program).leave ofTheVisitor)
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
