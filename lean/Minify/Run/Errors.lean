import Minify.Run.BuiltIns

/-!
# What a console says of an error

An error that nothing catches, and a promise that is rejected without a handler, come to the developer console, where one sees them. `Page.Tell` says what is there, as a text: of a value
its type and what it is, of an error its class, its name, its message and what it has of its own. Values are quoted, so two errors that differ in any of this have two texts. No code of
the script runs for it. Where a console shows more than is known here, the run stops (spec 010 FR9): an object that is no error, a getter, an object in a property.

An error of the engine has words of the engine. They aren't known here, but it is known that the engine has made the error, so it isn't one that the script makes. Where an error was made
isn't said either, though a console shows it: a shorter script has everything in another place.

An engine can keep the message that an error was made with, and a script can change it afterwards. Consoles differ in which of the two they show, so the text has both.
-/

namespace Minify.Page

open Ecma Ecma.Machine Ecma.Notation
open Host.Test (operation undef unused agentRecord)
open BuiltIns (v yes no null)

def text (s : Utf16) : Expr := .lit (.string s)
def joined (parts : List Expr) : Expr := .prim .stringConcat parts

/-- In the place of a text where it isn't known what a console shows. -/
def unknown : Expr := .lit (.enum n%"unknown")

def quoted (s : Expr) : Expr := .call n%"QuoteJSONString" [s]

/-- `Page.TellAValue ( _value_ )`: a value that is no object. -0 isn't 0 in a console, and *"7"* isn't 7. -/
def tellAValue : Alg := operation n%"Page.TellAValue" [n%"value"] [
  .if_ 1 (.or [.isA (v n%"value") .object, .is (v n%"value") unknown]) [.return_ 0x0101 unknown] [],
  .if_ 2 (.isA (v n%"value") .string) [.return_ 0x0201 (quoted (v n%"value"))] [],
  .if_ 3 (.isA (v n%"value") .symbol) [
    .if_ 0x0301 (.is (.field (v n%"value") n%"Description") undef) [.return_ 0x030101 (text u%"Symbol()")] [],
    .return_ 0x0302 (joined [text u%"Symbol(", quoted (.field (v n%"value") n%"Description"), text u%")"])] [],
  .if_ 4 (.is (v n%"value") (.lit (.number .negativeZero))) [.return_ 0x0401 (text u%"-0")] [],
  .let_ 5 n%"text" (.mustBeNormal (.call n%"ToString" [v n%"value"])),
  .if_ 6 (.isA (v n%"value") .bigint) [.return_ 0x0601 (joined [v n%"text", text u%"n"])] [],
  .return_ 7 (v n%"text")]

def ofProperty (a : Name) (o p : Expr) : Expr := .prim .attribute [.prim .ownProperty [o, p], .lit (.field a)]

/-- `Page.Find ( _O_, _P_ )`: the value of a property of the object or of what it inherits from, or *undefined*. -/
def find : Alg := operation n%"Page.Find" [n%"O", n%"P"] [
  .while_ 1 (.not (.is (v n%"O") null)) [
    .if_ 0x0101 (.hasSlot (v n%"O") n%"ProxyTarget") [.return_ 0x010101 unknown] [],
    .if_ 0x0102 (.pred .hasOwnProperty [v n%"O", v n%"P"]) [
      .if_ 0x010201 (.pred .isDataProperty [.prim .ownProperty [v n%"O", v n%"P"]]) [.return_ 0x01020101 (ofProperty n%"Value" (v n%"O") (v n%"P"))] [.return_ 0x01020201 unknown]] [],
    .set 0x0103 (v n%"O") (.field (v n%"O") n%"Prototype")],
  .return_ 2 undef]

def told (value : Expr) : Expr := .call n%"Page.TellAValue" [value]

/-- The text goes on. -/
def says (p : StepPath) (parts : List Expr) : Notation.Step := .act p .appendAll [.list parts, v n%"said"]

/-- `Page.Tell ( _thrown_ )`: what a console says of a value that was thrown, as a String, or ~unknown~. -/
def tell : Alg := operation n%"Page.Tell" [n%"thrown"] [
  .if_ 1 (.not (.isA (v n%"thrown") .object)) [.return_ 0x0101 (told (v n%"thrown"))] [],
  .if_ 2 (.not (.hasSlot (v n%"thrown") n%"ErrorData")) [.return_ 0x0201 unknown] [],
  .let_ 3 n%"class" (.call n%"Page.Find" [v n%"thrown", text u%"constructor"]),
  .if_ 4 (.isA (v n%"class") .object) [.set 0x0401 (v n%"class") (.call n%"Page.Find" [v n%"class", text u%"name"])] [],
  .let_ 5 n%"said" (.list [text u%"error of class ", told (v n%"class"), text u%", named "]),
  -- A DOMException has its name and its message in slots, and its prototype has getters for them.
  .if_ 6 (.hasSlot (v n%"thrown") n%"message") [
    says 0x0601 [told (.field (v n%"thrown") n%"name")],
    .if_ 0x0602 (.isA (.field (v n%"thrown") n%"message") .string) [says 0x060201 [text u%", says ", told (.field (v n%"thrown") n%"message")]] [
      says 0x060202 [text u%", made by the engine"]]] [
    says 0x0603 [told (.call n%"Page.Find" [v n%"thrown", text u%"name"])],
    .let_ 0x0604 n%"made" (.field (v n%"thrown") n%"ErrorData"),
    .if_ 0x0605 (.is (v n%"made") undef) [says 0x060501 [text u%", made by the engine"]] [
      says 0x060502 [text u%", says ", told (.call n%"Page.Find" [v n%"thrown", text u%"message"])],
      .if_ 0x060503 (.isA (v n%"made") .string) [says 0x06050301 [text u%", made with ", told (v n%"made")]] []]],
  .if_ 7 (.or [.not (.pred .isEmpty [.prim .ownSymbolKeys [v n%"thrown"]]), .not (.pred .isEmpty [.prim .ownArrayIndexKeys [v n%"thrown"]])]) [.return_ 0x0701 unknown] [],
  .forEach 8 n%"P" (.prim .ownStringKeys [v n%"thrown"]) [
    -- Names that an engine gives an error before the script does.
    .if_ 0x0801 (.or [isOneOf n%"P" (BuiltIns.ofErrors.drop 1), .not (.pred .isDataProperty [.prim .ownProperty [v n%"thrown", v n%"P"]])]) [.return_ 0x080101 unknown] [],
    .if_ 0x0802 (.is (ofProperty n%"Enumerable" (v n%"thrown") (v n%"P")) yes) [says 0x080201 [text u%", has "]] [says 0x080202 [text u%", has the hidden "]],
    says 0x0803 [quoted (v n%"P"), text u%": ", told (ofProperty n%"Value" (v n%"thrown") (v n%"P"))]],
  .if_ 9 (.contains (v n%"said") unknown) [.return_ 0x0901 unknown] [],
  .return_ 10 (.prim .join [v n%"said", text u%""])]

/-! ## Promises that are rejected without a handler (HTML §8.1.4.7 and §8.1.6.4) -/

/-- “the about-to-be-notified rejected promises list”. HTML has it in the global object. These pages have one, and a job may run without a realm, so here it is in the Agent Record. Beside
each promise is what there was to tell when it was rejected. -/
def rejected : Expr := .field agentRecord n%"AboutToBeNotified"

def isOfThePromise (x : Name) : Cond := .is (.field (v x) n%"Promise") (v n%"promise")

/-- HostPromiseRejectionTracker ( _promise_, _operation_ ): a promise that gets its handler in time leaves the list. One that gets it later was reported already, and these pages have no
`rejectionhandled` event. -/
def tracker : Alg := operation n%"HostPromiseRejectionTracker" [n%"promise", n%"operation"] [
  .if_ 1 (.is (v n%"operation") (text u%"reject")) [
    .act 0x0101 .append [.record n%"Record" [n%"Promise", n%"Told"] [v n%"promise", .call n%"Page.Tell" [.field (v n%"promise") n%"PromiseResult"]], rejected]] [
    .if_ 0x0102 (.exists_ n%"r" rejected (isOfThePromise n%"r")) [.act 0x010201 .remove [.find n%"r" rejected (isOfThePromise n%"r"), rejected]] []],
  .return_ 2 unused]

/-- What a page does for the console: a text comes to it, from an error that nothing catches or from a promise. -/
structure Console where
  exception : Expr → Expr
  rejection : Expr → Expr

/-- `Page.Report ( _thrown_ )`: an error that nothing catches. -/
def Console.report (c : Console) : Alg := operation n%"Page.Report" [n%"thrown"] [
  .let_ 1 n%"told" (.call n%"Page.Tell" [v n%"thrown"]),
  .if_ 2 (.is (v n%"told") unknown) [stop 0x0201] [],
  .perform 3 (c.exception (v n%"told")),
  .return_ 4 unused]

/-- `Page.NotifyAboutRejectedPromises ( )`: when everything is done that belongs to an event, each promise of the list that still has no handler is reported, in the order in which they
were rejected. Before that the window hears of it in an `unhandledrejection` event, which these pages don't make: a script that listens to it stops. A browser can take the text when the
promise is rejected or when it reports it, so a run stops for an error that has changed meanwhile. -/
def Console.notify (c : Console) : Alg := operation n%"Page.NotifyAboutRejectedPromises" [] [
  .let_ 1 n%"list" rejected,
  .if_ 2 (.pred .isEmpty [v n%"list"]) [.return_ 0x0201 unused] [],
  .set 3 rejected (.list []),
  .forEach 4 n%"r" (v n%"list") [
    .if_ 0x0401 (.is (.field (.field (v n%"r") n%"Promise") n%"PromiseIsHandled") no) [
      .let_ 0x040101 n%"told" (.call n%"Page.Tell" [.field (.field (v n%"r") n%"Promise") n%"PromiseResult"]),
      .if_ 0x040102 (.or [.is (v n%"told") unknown, .not (.is (v n%"told") (.field (v n%"r") n%"Told"))]) [stop 0x04010201] [],
      .perform 0x040103 (c.rejection (v n%"told"))] []],
  .return_ 5 unused]

def Console.algs (c : Console) : List Alg := [tellAValue, find, tell, c.report, c.notify]

/-- The list, empty, before the script runs. -/
def startsTheList (p : StepPath) : Notation.Step := .set p rejected (.list [])
def reports (p : StepPath) (thrown : Expr) : Notation.Step := .perform p (.call n%"Page.Report" [thrown])
def notifies (p : StepPath) : Notation.Step := .perform p (.call n%"Page.NotifyAboutRejectedPromises" [])

/-- The console of lean-web's test host. It has one kind of error, so the text says that it was a promise. -/
def console : Console where
  exception told := .call n%"HostReportError" [told]
  rejection told := .call n%"HostReportError" [joined [text u%"in a promise: ", told]]

end Minify.Page
