import PropagationCases

/-! Two interchangeable sources of numeric facts. Fixed uses the three
    mandatory equations directly, with no pool or pruning. Generated keeps
    the complete inferred predicate in each application's loop invariant. -/
namespace Theseus.Tests.Templates
open Framework Framework.Propagation PropagationCases

structure Facts (l : Loop) where
  valid : Point → Prop
  init : ∀ n, valid (start n)
  read : ∀ {v}, valid v → Basis (profile l) v
  step : ∀ {v}, valid v → allowed (profile l) v .back →
    valid (move (profile l) v) ∧ rank (move (profile l) v) < rank v

theorem positive (l : Loop) : 0 < (profile l).pace := by
  cases l <;> decide

def direct (l : Loop) : Facts l where
  valid := Basis (profile l)
  init := Basis.start _
  read := id
  step := by
    intro v h active
    change v.x < v.size at active
    have stride := positive l
    exact ⟨h.move active,by simp only [rank,move]; omega⟩

def inferred (l : Loop) (mode : Method) : Facts l where
  valid := holds (proposal l mode).facts
  init := (PropagationCases.checked l mode).init
  read := (PropagationCases.checked l mode).read
  step := (PropagationCases.checked l mode).step

theorem same (l : Loop) (mode : Method) (v : Point) :
    (direct l).valid v ↔ (inferred l mode).valid v :=
  ⟨(PropagationCases.checked l mode).write,(PropagationCases.checked l mode).read⟩

theorem Facts.stop {l : Loop} (arm : Facts l) {v : Point}
    (h : arm.valid v) (done : allowed (profile l) v .exhausted) :
    v.size ≤ v.x ∧ v.x < v.size + (profile l).pace ∧ v.paid = (profile l).fee*v.tick := by
  have pos := positive l
  have cap := (arm.read h).limit
  exact ⟨done,by omega,(arm.read h).slots⟩

/-- The profiles of reverse and checksum have identical arithmetic. A site
    index still prevents using a certificate from one operation at the other. -/
example : profile .reverse = profile .checksum := rfl
example : Facts .reverse := by
  fail_if_success exact inferred .checksum .branch
  exact direct _

theorem overstep : ¬ (direct .series).valid ⟨3,6,3,0⟩ := by
  intro bad
  have : 6 ≤ 3+(2-1) := bad.limit
  contradiction

theorem badPayment : ¬ (direct .checksum).valid ⟨2,1,1,0⟩ := by
  intro bad
  have : 0 = 1*1 := bad.slots
  contradiction

#print axioms same
#print axioms overstep
#print axioms badPayment
end Theseus.Tests.Templates
