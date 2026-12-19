import Theseus.Logic

/-! Public indexed rules. A single allocation can contain a readable
element and a live but indeterminate neighbor. -/
open Theseus Theseus.Logic Iris Iris.BI
local bi (IProp CppGF)
namespace IndexedExamples
open Theseus.Logic.Indexed

private def row : Block :=
  { storage := .auto, ty := some .int, size := 2, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 11) }
private def m : Memory := {blocks := #[none, some row]}

private theorem left : Slot m ⟨1,0⟩ row 0 .int .live (.num 11) :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩

private theorem right : Slot m ⟨1,1⟩ row 0 .int .live .uninit :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : m.load (.loc ⟨1,1⟩) = .error (.ub "read of indeterminate value") :=
  right.uninitialized

example : ∃ out, m.write (.loc ⟨1,1⟩) (.num 29) = .ok out ∧
    out.load (.loc ⟨1,0⟩) = .ok (.num 11) ∧ out.load (.loc ⟨1,1⟩) = .ok (.num 29) := by
  obtain ⟨_,h⟩ := right.frame left (by decide) (.num 29)
  exact ⟨_,right.write _,h.load (by simp),
    (right.after (w := .num 29) trivial).load (by simp)⟩

example (γ : GName) :
    heap γ m ∗ cell γ ⟨1,1⟩ 0 .int .live .uninit ∗ integer γ ⟨1,0⟩ 0 11 ⊢ |==>
    (heap γ (put m ⟨1,1⟩ row (.num 29)) ∗ integer γ ⟨1,1⟩ 0 29 ∗ integer γ ⟨1,0⟩ 0 11) :=
  Indexed.write_frame (w := .num 29) right trivial _

-- A scalar fragment cannot be combined with a second typed fragment,
-- even if the second claims a different type or generation.
example (γ : GName) (a : Addr) (g n : Nat) :
    point γ a g 11 ∗ cell γ a n (.ptr .int) .reserved .uninit ⊢ False := by
  iintro ⟨X,Y⟩
  ihave X := of_point $$ X
  unfold integer
  iapply Indexed.exclusive $$ [$X $Y]

example (γ : GName) :
    heap γ m ∗ integer γ ⟨1,0⟩ 1 11 ⊢ False :=
  Indexed.wrong_generation (b := row) rfl (by decide)

end IndexedExamples
