import BoundaryMode
import Theseus.Applications.StopStrict
import Theseus.Applications.StopPermitted
import Theseus.Applications.StopGate
import Theseus.Applications.StopDeclined

namespace BoundaryReplay
open Theseus Logic Framework Framework.LifetimeBoundary Applications.Stop
open scoped CoreLife.Validator

/-- The send/check parameters have expired. In the strict version,
    even the still-waiting handler and its continuation remain behind
    the barrier. The other version reaches the typed handler directly. -/
def send (block : Bool) : LifetimeBoundary.Target :=
  { location := ⟨3,0⟩, payload := 38
    batches := List.replicate (if block then 4 else 5) (.scope [])
    result := if block then .stopped Boundary.reason else .caught 38
    suspended := fun k vs m => vs = [] ∧ m.blocks.size = 4 ∧
      m.blocks[1]? = some none ∧ m.blocks[2]? = some none ∧
      ∃ body after,
        k = (if block then [.barrier,.drop,.leave] else []) ++
          .handler [(some ⟨"d2",.int,false⟩,body)] [] :: after }

theorem strictCheck : Check strict (initial strict) (send true) := by
  replay_boundary
  exact ⟨rfl,rfl,rfl,rfl,_,_,rfl⟩

theorem permittedCheck : Check permitted (initial permitted) (send false) := by
  replay_boundary
  exact ⟨rfl,rfl,rfl,rfl,_,_,rfl⟩


/-- At the stricter constructor's barrier the parent registration is
    still pending. On propagation, failing that registration retires the
    receiver before the handler and never enters its ordinary destructor. -/
def constructAtBarrier (block : Bool) : LifetimeBoundary.Target :=
  { location := ⟨6,0⟩, payload := 17
    batches := List.replicate 4 (.scope []) ++
      (if block then [] else [.failed ⟨2,0⟩ 0 "_ZN4GateD1Ev" [],.scope []])
    result := if block then .stopped Boundary.reason else .caught 34
    suspended := fun k vs m => vs = [] ∧ m.blocks.size = 7 ∧
      m.load (.loc ⟨1,0⟩) = .ok (.num 17) ∧
      if block then
        ∃ tail b, k = .barrier :: .drop :: .register "_ZN4GateD1Ev" (.loc ⟨2,0⟩) :: tail ∧
          Failure.Aborted m ⟨2,0⟩ b []
      else m.blocks[2]? = some none ∧
        ∃ body after, k = .handler [(some ⟨"d4",.int,false⟩,body)] [] :: after }

private theorem pending {k : Code} {m : Memory} {tail : Code} {b : Block}
    (code : k = .barrier :: .drop :: .register "_ZN4GateD1Ev" (.loc ⟨2,0⟩) :: tail)
    (broken : Failure.Aborted m ⟨2,0⟩ b []) :
    ∃ tail b, k = .barrier :: .drop :: .register "_ZN4GateD1Ev" (.loc ⟨2,0⟩) :: tail ∧
      Failure.Aborted m ⟨2,0⟩ b [] := ⟨_,_,code,broken⟩

theorem gateCheck : Check gate (initial gate) (constructAtBarrier true) := by
  replay_boundary
  refine ⟨rfl,by lifetime_eq,by lifetime_eq,?_⟩
  simp only [↓reduceIte]
  apply pending
  case code => rfl
  case broken => cpp_pending

theorem declinedCheck : Check declined (initial declined) (constructAtBarrier false) := by
  replay_boundary
  refine ⟨rfl,by lifetime_eq,by lifetime_eq,?_⟩
  simp only [Bool.false_eq_true,↓reduceIte]
  exact ⟨rfl,_,_,rfl⟩

theorem strictVerified : Boundary.Verified strict 38 (.stopped Boundary.reason) := strictCheck.path
theorem permittedVerified : Boundary.Verified permitted 38 (.caught 38) := permittedCheck.path
theorem gateVerified : Boundary.Verified gate 17 (.stopped Boundary.reason) := gateCheck.path
theorem declinedVerified : Boundary.Verified declined 17 (.caught 34) := declinedCheck.path

#print axioms strictVerified
#print axioms permittedVerified
#print axioms gateVerified
#print axioms declinedVerified
end BoundaryReplay
