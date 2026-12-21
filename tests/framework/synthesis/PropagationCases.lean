import Theseus.Framework.PropagationProof
import Theseus.Framework.SelectionMode
import Theseus.Framework.WhileVC
import Theseus.Applications.ChainTurn
import StrideSource
import InvariantCases
import ConditionsLoop
import WhileSearch

/-! The public development panel. A coordinate is the distance from
the starting cursor, the number of cleared cells, or the number of
links transferred. Paid slots count back edges only. Initialization,
cleanup and stopping tests remain on their respective source edges. -/
namespace Theseus.Tests.PropagationCases
open Framework Framework.Propagation
open Applications.Nodes RecurrenceCases

def strideDecl := cpp_select% (select StrideSource.program_declarations (.free "stride_until")
  (some "int (int &, const int &)") (some "_Z12stride_untilRiRKi"))
def strideSite := cpp_select% (VC.loopSite strideDecl 0)
def turnSite := cpp_select% (VC.loopSite turnDecl 1)

inductive Loop where
  | stride | series | erase | scan | reverse | checksum
  deriving DecidableEq, Repr

def profile : Loop → Profile
  | .stride => ⟨3,0,false⟩
  | .series => ⟨series.pair.d.toNat,0,false⟩
  | .erase => ⟨1,0,false⟩
  | .scan => ⟨1,4,true⟩
  | .reverse => ⟨1,1,false⟩
  | .checksum => ⟨checksum.pair.d.toNat,1,false⟩

def origin : Loop → Occurrence
  | .stride => ⟨``strideDecl,[0]⟩
  | .series => InvariantCases.scalarOrigin
  | .erase => ⟨``Erase.target,[0]⟩
  | .scan => ⟨``WhileSearch.method,[2]⟩
  | .reverse => ⟨``turnDecl,[0,1]⟩
  | .checksum => InvariantCases.listOrigin

def loops := [Loop.stride,.series,.erase,.scan,.reverse,.checksum]

#eval loops.forM fun l => IO.println (report (origin l) (profile l))

theorem source :
    (Occurrence.Node.stmt strideDecl.fn.body).atPath (origin .stride).path =
      some (.stmt strideSite.statement) ∧
    (Occurrence.Node.stmt seriesDecl.fn.body).atPath (origin .series).path =
      some (.stmt seriesSite.statement) ∧
    (Occurrence.Node.stmt Erase.target.fn.body).atPath (origin .erase).path =
      some (.stmt Erase.sweep.statement) ∧
    (Occurrence.Node.stmt WhileSearch.method.fn.body).atPath (origin .scan).path =
      some (.stmt WhileSearch.site.statement) ∧
    (Occurrence.Node.stmt turnDecl.fn.body).atPath (origin .reverse).path =
      some (.stmt turnSite.statement) ∧
    (Occurrence.Node.stmt checksumDecl.fn.body).atPath (origin .checksum).path =
      some (.stmt checksumSite.statement) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def proposal (l : Loop) (mode : Method) :=
  (propose (profile l) mode).getD ⟨.finite 0,[]⟩

set_option maxHeartbeats 2000000 in
theorem success (l : Loop) (mode : Method) :
    infer (profile l) mode = .ok (proposal l mode) := by
  cases l <;> cases mode <;> rfl

theorem checked (l : Loop) (mode : Method) : Verified (profile l) (proposal l mode) :=
  accepted (success l mode)

theorem comparison (l : Loop) (mode : Method) (v : Point) :
    holds (proposal l mode).facts v ↔ holds (proposal l .deletion).facts v :=
  agree (checked l mode) (checked l .deletion)

theorem counterexamples (l : Loop) :
    trial (profile l) .positive .initiation = false ∧
    trial (profile l) (.stride 0) .step = false ∧
    allowed (profile l) (start 1) .back ∧
    allowed (profile l) (move (profile l) (start 1)) .exhausted := by
  cases l <;> exact ⟨rfl,rfl,Nat.zero_lt_one,by change 1 ≤ _; decide⟩

theorem terminalMismatch :
    trial (profile .stride) .exactEnd .final = false ∧
    trial (profile .series) .exactEnd .final = false := ⟨rfl,rfl⟩

theorem pending : infer (profile .stride) .widening 7 = .error (.unknownFuel (.finite 33)) := rfl

theorem changed : check ⟨2,0,false⟩ (proposal .stride .constrained) = false := rfl

#print axioms source
#print axioms success
#print axioms checked
#print axioms comparison
end Theseus.Tests.PropagationCases
