import EcmaEngine.Model
import EcmaEngine.Profile
import Facts.Answers
import Facts.Web.Host
import Web.Meta.Fragment

/-!
# What the host of a page answers with unknowns, and what it refuses

`page_goes` would hold for a host that refuses everything. Here the kernel runs this one on a small page, and it answers what a page needs; and it says no to what depends on an
unknown or on where the cells are (spec 020 FR7).
-/

namespace Facts.HostTest

open Ecma

/-- The exact model, where the implementation answers nothing of its own. -/
abbrev M : Model := EcmaEngine.withAnswers .v8 fun _ _ _ => none

/-- An unknown Number and an unknown String. No cell of the page is at these addresses. -/
def aNumber : Ref := 1000000
def aString : Ref := 1000001

def K : Knowledge M.toSorts where
  shape r := match Nat.beq r aNumber, Nat.beq r aString with
    | true, _ => some .number
    | false, true => some (.string 100)
    | false, false => none
  make _ _ := none
  pieces _ := none

idl_fragment ofAPage := "[Exposed=Window] interface Switch { undefined turn(DOMString to, optional long steps = 2); };"

/-- What is declared, and an algorithm for the method: the object comes first, whatever the text calls it. -/
def source : Web.Bindings.Source where
  declared := Web.Bindings.declared ofAPage { other := fun _ => none, isDefined := fun id => Nat.beq id n%"Switch.turn" }
  slots := .ofSorted []
  params id := match Nat.beq id n%"Switch.turn" with
    | true => some [{ name := n%"thisObject" }, { name := n%"to" }, { name := n%"steps" }]
    | false => none

/-- The Record of an agent, and the store where it has the declarations, as the real host makes them. -/
def agent : Ref := (M.alloc M.empty n%"Record" []).1
def store : M.Store := (Web.Bindings.declarations source agent (M.alloc M.empty n%"Record" []).2).2

/-- What the host with unknowns answers. -/
def ask (alg : AlgId) (args : List (Value M)) (σ : M.Store := store) (s : Web.State M := {}) : HostAnswer M (Web.State M) Host.Choice :=
  (K.page M (K.bindings source agent)).op alg args 1 σ s

def isRefused : HostAnswer M (Web.State M) Host.Choice → Bool
  | .stop _ => true
  | _ => false

/-- The Record that is answered. -/
def record? : HostAnswer M (Web.State M) Host.Choice → Option Ref
  | .value (.record r) _ _ => some r
  | _ => none

/-- spec 020 FR8: an interface is there when its declaration is in the store, and so is a type. Before that they are refused, and so is a name that no IDL declares. -/
theorem interfaces_have_to_be_there :
    ((record? (ask n%"TheInterface" [.str (M.strLit u%"Switch")])).isSome && (record? (ask n%"TheIDLType" [.str (M.strLit u%"sequence<Switch?>")])).isSome &&
      isRefused (ask n%"TheInterface" [.str (M.strLit u%"Switch")] M.empty) && isRefused (ask n%"TheInterface" [.str (M.strLit u%"Lamp")]) &&
      isRefused (ask n%"TheInterface" [.sym aString])) = true := by decide +kernel

/-- The first operation of the interface, and its first argument. -/
def turn : Option (Ref × Ref) := match record? (ask n%"TheInterface" [.str (M.strLit u%"Switch")]) with
  | some i => match M.field store i n%"regular operations" with
    | .list l => match M.elem store l 0 with
      | some (.record op) => match M.field store op n%"arguments" with
        | .list as => match M.elem store as 0 with
          | some (.record a) => some (op, a)
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | none => none

/-- A call of the method on an object with an unknown, where a second one is missing. -/
def called (σ : M.Store) : HostAnswer M (Web.State M) Host.Choice := match turn, M.alloc σ n%"List" [] with
  | some (op, _), (l, σ) => ask n%"PerformTheMethodSteps" [.record op, .obj 7, .list l] (M.setElems σ l [.sym aNumber, .enum n%"missing"])
  | none, _ => .stop .invalidChoice

/-- spec 020 FR8: an unknown goes along to the steps of a method, as the argument that it is. When the name of an argument is unknown, nobody knows which one that is. -/
theorem methods_take_unknowns : ((match called store with | .call n%"Switch.turn" [.obj 7, .sym r] _ _ => Nat.beq r aNumber | _ => false) &&
    (match turn with | some (_, a) => isRefused (called (M.setField store a n%"identifier" (.sym aString))) | none => false)) = true := by decide +kernel

/-- spec 020 FR8: the real cells are elsewhere, so nobody knows which of two objects is older. -/
theorem ages_are_refused : (isRefused (ask n%"WasCreatedBefore" [.obj 1, .obj 2]) && isRefused (ask n%"WasCreatedBefore" [.obj 2, .obj 1])) = true := by decide +kernel

/-- The state after an operation that has one. -/
def after : HostAnswer M (Web.State M) Host.Choice → Web.State M
  | .value _ _ s => s
  | _ => { turn := .task 0 }

/-- spec 020 FR8: a microtask waits with the unknown that it has captured, and comes back with it. -/
theorem microtasks_keep_unknowns :
    (let s := after (ask n%"EnqueueAMicrotask" [.closure 5 [.sym aNumber]])
    (match ask n%"HasAMicrotask" [] store s with | .value (.bool b) _ _ => b | _ => false) &&
      (match ask n%"DequeueAMicrotask" [] store s with | .value (.closure 5 [.sym r]) _ s => Nat.beq r aNumber && s.microtasks.isEmpty | _ => false) &&
      isRefused (ask n%"DequeueAMicrotask" [])) = true := by decide +kernel

/-- An object with an error's message. -/
def thrown (message : Value M) : Ref × M.Store := M.alloc store n%"Object" [(n%"ErrorData", .undefined), (n%"name", .str (M.strLit u%"TypeError")), (n%"message", message)]

/-- spec 020 FR8: an error that nothing caught is logged when its message is known. -/
theorem known_errors_are_logged :
    ((match thrown (.str (M.strLit u%"no")) with | (o, σ) => match ask n%"LogAnError" [.enum n%"exception", .obj o, .str (M.strLit u%"")] σ with
        | .value _ _ s => match s.ledger.errors with | [e] => e.name == "TypeError" && e.message == "no" | _ => false
        | _ => false) &&
      (match thrown (.sym aString) with | (o, σ) => isRefused (ask n%"LogAnError" [.enum n%"exception", .obj o, .str (M.strLit u%"")] σ))) = true := by decide +kernel

/-- spec 025 FR2: the theorem is about lean-web's page on the exact model, with WebAssembly and every filling. -/
theorem goes_on_the_exact_model (F : Filling EcmaEngine.sorts) (hF : Filling.Knows (M := M) F K) (agent : Ref) :
    HostGoes (K.page M (K.bindings source agent)) (Web.environment M (Web.Bindings.bindings source (F.addr agent)) Web.Assembly.own).toOps (fun _ _ => Eq) F (Exact.Filled F)
      fun _ _ => PageFilled (M := M) F SameOutside :=
  page_goes (M := M) (Exact.fills .v8 _ F) hF sameOutside source agent id assembly_alone

end Facts.HostTest
