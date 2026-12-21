import tests.framework.pure.LinkedRoom

namespace Theseus.Tests.LinkedControls
open Framework.Pure LinkedRoom

/-- Direct local comparison under exactly the same natural-number assumptions. -/
theorem direct {x y z : Nat} (budget : x + y ≤ 2^31) (paid : z + 1 ≤ y) :
    x < 2^31 ∧ x + 1 + z ≤ 2^31 := by omega

theorem sizes : carry.cost = 3 ∧ LinkedRoom.allocate.cost = 5 := by decide
theorem omitted : Linear.check rows available (.add carry .missing) = false := by decide
theorem selfReference : Linear.check rows keep (.add (.cite 0) (.cite 3)) = false := by decide
theorem unrelated : Linear.check rows keep (.add (.cite 0) (.cite 2)) = false := by decide
theorem wrongCut : Linear.check rows available carry = false := by decide

/-- A producer omitting the declaration charge would report one extra slot. -/
theorem lostCharge : Linear.check
    [⟨-1,-1,0,2147483648⟩, ⟨0,1,-1,0⟩, ⟨0,0,1,0⟩] available LinkedRoom.allocate = false := by decide

theorem exhausted : ¬ (∀ x y z : Nat, x + y ≤ 2^31 → z ≤ y → x < 2^31) :=
  fun claim => (by decide : ¬(2147483648 < 2^31)) (claim 2147483648 0 0 (by decide) (by decide))

def twoSlots : Affine := ⟨-1,0,-1,2147483646⟩
theorem stronger : Linear.check rows twoSlots carry = false := by decide
theorem tight : Valid ⟨2147483646,2,1⟩ rows ∧
    ¬Affine.Holds ⟨2147483646,2,1⟩ twoSlots :=
  ⟨context (x := 2147483646) (y := 2) (z := 1) (by decide) (by decide),by
    unfold Affine.Holds
    decide⟩

#print axioms direct
#print axioms lostCharge
#print axioms tight

end Theseus.Tests.LinkedControls
