import RemoveFacts
import InvariantSeries
import InvariantList

namespace Theseus.Tests.Remove
open Framework Framework.Propagation PropagationCases

/-- Keep the old numeric meaning at every point, including immediately
before an early exit. The application proofs do not use this equality. -/
theorem agrees (l : Loop) (method : Method) (v : Point) :
    (assemble l (inferCap l) (inferFields l) (inferDrop l)).valid v ↔
      (Templates.inferred l method).valid v := by
  refine ⟨fun h => (PropagationCases.checked l method).write
    ((assemble l (inferCap l) (inferFields l) (inferDrop l)).read h),?_⟩
  intro h
  have values := (Templates.inferred l method).read h
  constructor
  · intro c hc
    have pace : (profile l).pace ≤ c+1 := of_decide_eq_true (List.mem_filter.mp hc).2
    have bound := values.limit
    omega
  · intro a ha b hb
    exact (exactFields _ _ _ _ ha hb).mpr ⟨values.stride,values.slots⟩

/-- The two projections do not imply one another. These abstract points
show insufficiency of a premise, without claiming runtime reachability. -/
theorem needsCap (l : Loop) :
    let v := move (profile l) (start 0)
    (inferFields l).actual v ∧ ¬ Cap (profile l) v := by
  have pos := Templates.positive l
  constructor
  · intro a ha b hb
    apply (exactFields _ _ _ _ ha hb).mpr
    simp [Fields,move,start]
  · simp only [Cap,move,start]
    omega

theorem needsFields (l : Loop) :
    (inferCap l).actual ⟨1,0,1,0⟩ ∧ ¬ Fields (profile l) ⟨1,0,1,0⟩ := by
  refine ⟨fun _ _ => Nat.zero_le _,?_⟩
  have pos := Templates.positive l
  intro bad
  have x : 0 = (profile l).pace * 1 := bad.1
  omega

theorem needsPayment :
    let v : Point := ⟨1,1,1,3⟩
    Cap (profile .scan) v ∧ v.x = (profile .scan).pace*v.tick ∧
      ¬ Fields (profile .scan) v := by
  refine ⟨Nat.le_refl _,rfl,?_⟩
  intro h
  have missing : (3 : Nat) = 4 * 1 := h.2
  contradiction

theorem wrongRank (l : Loop) :
    let p := profile l
    let a := start 1
    allowed p a .back ∧
      Invariant.Event.stuck .elapsed (.move (project a) (project (move p a))) = true ∧
      choose p = some .distance := by
  cases l <;> exact ⟨Nat.zero_lt_one,rfl,rfl⟩

#print axioms agrees
#print axioms needsCap
#print axioms needsFields
#print axioms needsPayment
#print axioms wrongRank
end Theseus.Tests.Remove

/-! The distinct nonlinear and chain grammar already has independent
atom and rank fuel. Cut one to zero, restore only the omitted component
and check the same advance as in InvariantSeries and InvariantList. -/
namespace Theseus.Tests.Remove.Grammar
open Framework Framework.Invariant InvariantCases RecurrenceCases

def noRank : Budget := { ranks := 0 }
def noAtoms : Budget := { atoms := 0 }

theorem reports :
    issues scalarTask noRank (suggest scalarTask noRank) =
      [.omitted 0 5,.missingRank .distance] ∧
    issues listTask noRank (suggest listTask noRank) =
      [.omitted 0 5,.missingRank .remaining] ∧
    issues scalarTask noAtoms (suggest scalarTask noAtoms) =
      [.omitted 35 0,.unavailableCurve] ∧
    issues listTask noAtoms (suggest listTask noAtoms) =
      [.omitted 37 0,.unavailableCurve] := ⟨rfl,rfl,rfl,rfl⟩

theorem refused :
    check scalarTask (suggest scalarTask noRank) (-4) = false ∧
    check listTask (suggest listTask noRank) 1 = false ∧
    check scalarTask (suggest scalarTask noAtoms) (-4) = false ∧
    check listTask (suggest listTask noAtoms) 1 = false := ⟨rfl,rfl,rfl,rfl⟩

def distance := { suggest scalarTask noRank with rank := some .distance }
def remaining := { suggest listTask noRank with rank := some .remaining }
def curve := { suggest scalarTask noAtoms with atoms :=
  [.nonneg .x,.nonneg .y,.overshoot,.linear .x 2,.curve (-4)] }
def split := { suggest listTask noAtoms with atoms :=
  [.nonneg .x,.nonneg .y,.upper .x,.split,.reverse,.linear .x 1,.curve 1] }

theorem repaired :
    distance = scalarProposal ∧ curve = scalarProposal ∧
    remaining = listProposal ∧ split = listProposal := ⟨rfl,rfl,rfl,rfl⟩

theorem missingIdentity : check listTask {split with atoms := split.atoms.erase .reverse} 1 = false := rfl

def ScalarStep (s : Script) := ∀ {n : Nat} {a : RecurrenceSeries.Index},
    s.Holds scalarTask (InvariantSeries.view n a) → decide (a.value.x < (n : Int)) = true →
    let b : RecurrenceSeries.Index := ⟨a.time+1,series.pair.step a.value⟩
    s.Holds scalarTask (InvariantSeries.view n b) ∧
      s.measure (InvariantSeries.view n b) < s.measure (InvariantSeries.view n a)

def ChainStep (s : Script) := ∀ {all : List Library.IntList.Node} {a b : RecurrenceChecksum.Index},
    s.Holds listTask (InvariantList.view all a) → RecurrenceChecksum.Move a b →
    s.Holds listTask (InvariantList.view all b) ∧
      s.measure (InvariantList.view all b) < s.measure (InvariantList.view all a)

theorem scalarStep {s : Script} (valid : Laws scalarTask s (-4)) : ScalarStep s :=
  fun h more => valid.advance h (by intro bad; contradiction) more

theorem chainStep {s : Script} (valid : Laws listTask s 1) : ChainStep s := by
  intro _ _ _ h step
  cases step
  exact valid.advance h (fun _ => ⟨rfl,rfl⟩) rfl

theorem scalarRank : ScalarStep distance := scalarStep (certified rfl)
theorem scalarAtoms : ScalarStep curve := scalarStep (certified rfl)
theorem chainRank : ChainStep remaining := chainStep (certified rfl)
theorem chainAtoms : ChainStep split := chainStep (certified rfl)

#print axioms reports
#print axioms refused
#print axioms repaired
#print axioms missingIdentity
#print axioms scalarRank
#print axioms scalarAtoms
#print axioms chainRank
#print axioms chainAtoms
end Theseus.Tests.Remove.Grammar
