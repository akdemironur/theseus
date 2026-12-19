import Theseus.Logic.Heap

/-! Integer permission transport across a known number of slots.
The values and unrelated blocks can remain symbolic. -/
namespace Theseus.Framework
open Logic

/-- The unindexed integer interpretation can mention a block only when
its type and lifetime permit an active scalar. The test is conservative. -/
def activeInt (slot : Option (Option Block)) : Bool :=
  slot.join.any fun b => b.ty == some .int && b.phase == .live

def Keeps (m out : Memory) (a : Addr) (n : Nat) : Prop :=
  ∀ j b z, j < n → a.block ≠ j → HasInt m ⟨j,0⟩ b z → out.blocks[j]? = m.blocks[j]?

namespace Keeps
variable {m out : Memory} {a : Addr} {n : Nat}

theorem empty : Keeps m out a 0 := fun _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)

theorem step (slot : a.block = n ∨ out.blocks[n]? = m.blocks[n]? ∨ activeInt m.blocks[n]? = false)
    (previous : Keeps m out a n) : Keeps m out a (n+1) := by
  intro j b z lt diff live
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp lt) with eq|lt
  · subst j
    rcases slot with same|same|inactive
    · exact False.elim (diff same)
    · exact same
    · have present : m.blocks[n]? = some (some b) := live.present
      rw [present] at inactive
      simp [activeInt,live.ty,live.live] at inactive
      contradiction
  · exact previous _ b z lt diff live

theorem all (runtime : out.constantFloor = none) (h : Keeps m out a m.blocks.size) :
    Preserves m out a := fun j b z diff live =>
  live.transport (h j b z live.bound diff live) runtime

end Keeps

macro "cpp_preserve" : tactic =>
  `(tactic| (apply Keeps.all rfl
             repeat
               apply Keeps.step
               focus first
                 | exact .inl rfl
                 | exact .inr (.inl rfl)
                 | exact .inr (.inr rfl)
             exact Keeps.empty))

open Iris Iris.BI
theorem keepWorld {γ : Iris.GName} {m out : Memory} (h : Preserves m out Addr.null) :
    world γ m ⊢ world γ out :=
  world.transport fun j b z live => h j b z (Ne.symm live.nz) live

end Theseus.Framework
