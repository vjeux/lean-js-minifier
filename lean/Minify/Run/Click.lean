import Minify.Run.Page

/-!
# A page with a button

The smallest page that never ends: a script, one button, and a visitor who clicks it as often as they like. Each click is a choice of the run, so what
is said for every list of choices is said for any number of clicks (spec 010 FR4).

The script finds the button with `document.getElementById("button")`, listens with `addEventListener("click", f)`, and writes on it with
`textContent = …`, which is what can be seen. A listener gets no event. Whatever else a script asks of these objects stops the run (spec 010 FR9).
-/

namespace Minify.Click

open Ecma Ecma.Machine Ecma.Notation
open Facts (Source)

def v (x : Name) : Expr := .var x
def undef : Expr := .lit .undefined
def str (s : Utf16) : Expr := .lit (.string s)
def realm : Expr := .prim .currentRealm []

/-- What the page keeps in the realm's [[HostDefined]]: [[Button]] and [[Listeners]]. -/
def kept (f : Name) : Expr := .field (.field realm n%"HostDefined") f

def getElementById : Alg := Host.Test.function n%"Click.GetElementById" [n%"id"] [
  .let_ 1 n%"name" (.returnIfAbrupt (.call n%"ToString" [v n%"id"])),
  .if_ 2 (.is (v n%"name") (str u%"button")) [.return_ 0x0201 (kept n%"Button")] [],
  .return_ 3 (.lit .null)]

def addEventListener : Alg := Host.Test.function n%"Click.AddEventListener" [n%"type", n%"callback"] [
  .if_ 1 (.not (.is .thisValue (kept n%"Button"))) [Page.stop 0x0101] [],
  .if_ 2 (.not (.is (v n%"type") (str u%"click"))) [Page.stop 0x0201] [],
  .if_ 3 (.is (.call n%"IsCallable" [v n%"callback"]) (.lit (.bool false))) [Page.stop 0x0301] [],
  -- The same listener twice is there once.
  .if_ 4 (.contains (kept n%"Listeners") (v n%"callback")) [] [.act 0x0401 .append [v n%"callback", kept n%"Listeners"]],
  .return_ 5 undef]

def setTextContent : Alg := Host.Test.function n%"Click.SetTextContent" [n%"value"] [
  .if_ 1 (.not (.is .thisValue (kept n%"Button"))) [Page.stop 0x0101] [],
  .let_ 2 n%"text" (.returnIfAbrupt (.call n%"ToString" [v n%"value"])),
  .perform 3 (.call n%"HostPrint" [v n%"text"]),
  .return_ 4 undef]

/-- The visitor clicks the button: the host's operation, which is a choice. -/
def awaitClick : Alg := Host.Test.atomic n%"Click.AwaitClick" []

/-- `Click.Dispatch ( )`: the listeners are called, each with the button as *this*. An error of one is reported, and the next is called. -/
def dispatch : Alg := Host.Test.operation n%"Click.Dispatch" [n%"realm", n%"button", n%"listeners"] [
  .forEach 1 n%"listener" (v n%"listeners") (Host.Test.push 0x0101 n%"context" (v n%"realm") (.lit .null) ++ [
    .let_ 0x0102 n%"result" (.call n%"Completion" [.call n%"Call" [v n%"listener", v n%"button", .list []]]),
    .act 0x0103 .removeContext [v n%"context"],
    .if_ 0x0104 (.isA (v n%"result") (.completion .abrupt .any)) [
      Page.reports 0x010401 (.field (v n%"result") n%"Value")] [],
    .perform 0x0105 (.call n%"TestHost.RunTasks" [])]),
  Page.notifies 2,
  .return_ 3 (.lit (.enum n%"unused"))]

/-- The names that browsers have on an element or on the document. -/
def objectNames : Name := n%"Click.ObjectNames"
def tables : List (Name × List (Lit × Lit)) :=
  [(objectNames, BuiltIns.tableOf (Page.namesOfElements ++ (Names.ofInterfaces.filter fun (i, _) => [n%"Document", n%"Node", n%"EventTarget"].contains i).flatMap fun (_, s) => BuiltIns.namesIn s))]

def isMissing : Alg := Page.isMissingFrom n%"Click.IsMissing" objectNames
def missing : Cond := .is (.call n%"Click.IsMissing" [v n%"O", v n%"P"]) (.lit (.bool true))
def hasProperty : Alg := Page.hasPropertyUnless n%"Click.HasProperty" missing
def get : Alg := Page.getUnless n%"Click.Get" missing

/-- An object of the page: what it doesn't have, and browsers do, stops the run when it is asked for. -/
def pageObject (p : StepPath) (x : Name) : List Notation.Step :=
  .let_ (p * 256 + 1) x (.call n%"OrdinaryObjectCreate" [.field (.field (v n%"realm") n%"Intrinsics") n%"Object.prototype"]) ::
    BuiltIns.setMethods (p * 256 + 2) (v x) ((n%"HasProperty", hasProperty) :: (n%"Get", get) ::
      Page.globalMethods.filter fun m => [n%"OwnPropertyKeys", n%"GetPrototypeOf", n%"SetPrototypeOf"].contains m.1)

def function (behaviour : Alg) (name : Utf16) : Expr := Host.Test.newFunction behaviour name

def defineOn (p : StepPath) (o : Name) (name : Utf16) (value : Expr) : Notation.Step :=
  .perform p (.mustBeNormal (.call n%"CreateDataPropertyOrThrow" [v o, str name, value]))

/-- `Click.Main ( _sourceText_ )`: the page loads its script, and then the visitor clicks. -/
def mainAlg : Alg := Host.Test.operation n%"Click.Main" [n%"sourceText"] ([
  .let_ 1 n%"context" (.mustBeNormal (.call n%"TestHost.NewRealm" [])),
  .let_ 2 n%"realm" (.field (v n%"context") n%"Realm"),
  .let_ 3 n%"global" (.field (v n%"realm") n%"GlobalObject"),
  .act 4 .pushContext [v n%"context"],
  .perform 5 (.mustBeNormal (.internalMethod (v n%"global") n%"Delete" [str u%"$262"])),
  .perform 6 (.mustBeNormal (.internalMethod (v n%"global") n%"Delete" [str u%"print"]))] ++
  pageObject 7 n%"button" ++ [
  defineOn 8 n%"button" u%"addEventListener" (function addEventListener u%"addEventListener"),
  .perform 9 (.mustBeNormal (.call n%"DefinePropertyOrThrow" [v n%"button", str u%"textContent",
    .record n%"Property Descriptor" [n%"Get", n%"Set", n%"Enumerable", n%"Configurable"]
      [undef, function setTextContent u%"set textContent", .lit (.bool true), .lit (.bool true)]]))] ++
  pageObject 10 n%"document" ++ [
  defineOn 11 n%"document" u%"getElementById" (function getElementById u%"getElementById"),
  defineOn 12 n%"global" u%"document" (v n%"document"),
  .let_ 13 n%"listeners" (.list []),
  .set 14 (kept n%"Button") (v n%"button"),
  .set 15 (kept n%"Listeners") (v n%"listeners"),
  .act 16 .removeContext [v n%"context"]] ++
  BuiltIns.setMethods 17 (v n%"global") Page.globalMethods ++ [
  .perform 18 (.call n%"BuiltIns.Guard" [v n%"realm"]),
  Page.startsTheList 0x1201,
  .let_ 19 n%"result" (.call n%"TestHost.RunScript" [v n%"context", v n%"sourceText", undef]),
  .if_ 20 (.isA (v n%"result") (.kind .list)) [Page.stop 0x1401] [
    .if_ 0x1402 (.isA (v n%"result") (.completion .abrupt .any)) [
      Page.reports 0x140201 (.field (v n%"result") n%"Value")] []],
  .perform 21 (.call n%"TestHost.RunTasks" []),
  Page.notifies 0x1501,
  .repeat_ 22 [
    .perform 0x1601 (.call n%"Click.AwaitClick" []),
    .perform 0x1602 (.call n%"Click.Dispatch" [v n%"realm", v n%"button", v n%"listeners"])]])

/-- The button is the only element with an `id`, as `getElementById` says. -/
def mayBeAnElement : Alg := Host.Test.operation n%"Page.MayBeAnElement" [n%"name"] [
  .if_ 1 (.is (v n%"name") (str u%"button")) [.return_ 0x0101 (.lit (.bool true))] [],
  .return_ 2 (.lit (.bool false))]

def host : Notation.Program :=
  { Page.hostWith mayBeAnElement with
    algs := .ofEntries ((Page.hostWith mayBeAnElement).algs.toList ++
      ([mainAlg, dispatch, awaitClick, getElementById, addEventListener, setTextContent, isMissing, hasProperty, get].map fun a => (a.id, a)))
    tables := .ofEntries ((Page.hostWith mayBeAnElement).tables.toList ++ tables) }

def program (p : EcmaEngine.Profile) : Machine.Program :=
  let es := Page.asFarAsKnown ((Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program).leave Page.ofTheVisitor)
  match Run.Test262.withHost es EcmaParse.Es2026.AnnexB.edition.ops host with
  | .ok P => P
  | .error _ => { parser := EcmaParse.Es2026.AnnexB.edition.ops }

/-- The only thing that a visitor does here. -/
def isClick : Host.Choice → Bool
  | .userEvent (.click "button") => true
  | _ => false

/-- The page's host: lean-web's test host, and the click. -/
@[reducible] def hostOps (M : Model) : HostOps M where
  State := Host.Test.State M
  Choice := Host.Choice
  op alg args step σ s := match Nat.beq alg n%"Click.AwaitClick" with
    | true => .choose (Host.choose isClick fun _ => (.enum n%"unused", σ, s))
    | false => (Host.Test.environment M).toOps.op alg args step σ s

def start (p : EcmaEngine.Profile) (P : Machine.Program) (src : Source) : Config (Page.M p) (hostOps (Page.M p)) :=
  match Machine.start P (hostOps (Page.M p)) n%"Click.Main" [.text ((Page.M p).strOfUnits src)] {} with
  | .ok c => c
  | .error _ => ⟨[], [], 0, (Page.M p).empty, {}, 0⟩

/-- The page with a button as a script run. It takes every step of the text: no algorithm is answered at once (`Program.plain`). -/
def page (p : EcmaEngine.Profile) (P : Machine.Program := (program p).plain) : ScriptRun (Page.M p) where
  P := P
  H := hostOps (Page.M p)
  start := start p P
  observe c := Host.Observation.ofLedger c.host.ledger "" .completed

end Minify.Click
