import A
import AB
import ClientAB
import BA
import ClientBA
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode
import Theseus.Header
import Theseus.Library.Execution
import Theseus.Logic.WP

/-! The incompatible increment still resolves and links in either order.
    These roots import neither the failed provider nor any valid solution. -/
namespace BadSites
open Theseus Theseus.Framework Theseus.Logic

def a := cpp_select%
  (select Pair.a_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def aValue := cpp_select% (field Pair.a_declarations "Accumulator" "value")
def ab := cpp_select%
  (select Pair.ab_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def abValue := cpp_select% (field Pair.ab_declarations "Accumulator" "value")
def clientAB := cpp_select%
  (select Pair.clientAB_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def clientABValue := cpp_select% (field Pair.clientAB_declarations "Accumulator" "value")
def ba := cpp_select%
  (select Pair.ba_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def baValue := cpp_select% (field Pair.ba_declarations "Accumulator" "value")
def clientBA := cpp_select%
  (select Pair.clientBA_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def clientBAValue := cpp_select% (field Pair.clientBA_declarations "Accumulator" "value")

def literalAt {p : Program} (d : Definition p) : Option (Int × String) := do
  let .expr (.lit i n) ← (Occurrence.Node.stmt d.fn.body).atPath [0,1,0,1,0] | none
  return (n,i.atLoc)

def readAt {p : Program} (d : Definition p) (path : List Nat) : Option (String × String) := do
  let .expr (.member i _ key) ← (Occurrence.Node.stmt d.fn.body).atPath path | none
  return (key,i.atLoc)

structure Site {p : Program} (d : Definition p) (v : Member p) (slot : Nat) (id : String) : Prop where
  position : p.funcs[slot]? = some d.fn
  key : d.key = a.key
  signature : d.signature = a.signature
  field : v.field.id = id
  operand : literalAt d = some (2,"examples/deterministic/a/accumulator.hpp:12:13")
  read : readAt d [0,1,0,1,1,0] = some (v.field.id,"examples/deterministic/a/accumulator.hpp:12:17")
  stale : readAt d [0,1,0,1,0,0] = none

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem positions :
    Site a aValue 1 "d1" ∧ Site ab abValue 1 "d1" ∧ Site clientAB clientABValue 1 "d1" ∧
    Site ba baValue 6 "d6" ∧ Site clientBA clientBAValue 6 "d6" := by
  repeat' first | rfl | constructor

theorem incompatible :
    literalAt a ≠ some (1,"examples/deterministic/a/accumulator.hpp:12:13") := by
  rw [positions.1.operand]
  decide

theorem prefixes :
    Header.Linked Pair.a Pair.clientAB ∧ Header.Linked Pair.ab Pair.clientAB ∧
    Header.Linked Pair.ba Pair.clientBA := by
  refine ⟨?_,?_,?_⟩ <;> constructor <;> first | rfl | decide +kernel

theorem observedAB : OutcomeOf Pair.clientAB (.normal 8) :=
  Library.Execution.witness 512 (by decide +kernel)

theorem observedBA : OutcomeOf Pair.clientBA (.normal 8) :=
  Library.Execution.witness 512 (by decide +kernel)

theorem refute {p : Program} (w : OutcomeOf p (.normal 8)) :
    ¬ VerifiedMain p (· = 7) (fun _ => False) := by
  intro claim
  have impossible : (8 : Int) = 7 := Outcome.normal.inj (VerifiedMain.only claim w)
  contradiction

theorem rejectAB : ¬ VerifiedMain Pair.clientAB (· = 7) (fun _ => False) := refute observedAB
theorem rejectBA : ¬ VerifiedMain Pair.clientBA (· = 7) (fun _ => False) := refute observedBA

#print axioms positions
#print axioms incompatible
#print axioms prefixes
#print axioms observedAB
#print axioms observedBA
#print axioms refute
#print axioms rejectAB
#print axioms rejectBA
end BadSites
