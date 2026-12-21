import tests.framework.plan.ExtractionReplay

namespace Theseus.Tests.Extraction.Scale
open Framework Framework.Separation Logic Iris Iris.BI
local bi (IProp CppGF)

def idAt (n : Nat) : Occurrence := ⟨``Routes.both,[n]⟩
def down : Nat → Tree
  | 0 => .unit
  | n+1 => .pair (.leaf (idAt n)) (down n)

def up : Nat → Tree
  | 0 => .unit
  | n+1 => .pair (up n) (.leaf (idAt n))

def job (n : Nat) : Separation.Target := ⟨down n,up n,.unit⟩
def reversal (n : Nat) := freeze (job n) (List.range n).reverse

theorem direct (ρ : Table) (n : Nat) : denote ρ (down n) ⊢ denote ρ (up n) := by
  induction n with
  | zero => exact .rfl
  | succ n ih => exact (sep_mono_right ih).trans sep_comm.mp

theorem small (ρ : Table) : denote ρ (down 4) ⊢ denote ρ (up 4) :=
  Take.finish (sound ρ (s := reversal 4) (p := down 4) (q := up 4) (f := .unit) (by decide))

theorem larger (ρ : Table) : denote ρ (down 16) ⊢ denote ρ (up 16) :=
  Take.finish (sound ρ (s := reversal 16) (p := down 16) (q := up 16) (f := .unit) (by decide))

theorem directSmall (ρ : Table) : denote ρ (down 4) ⊢ denote ρ (up 4) := direct ρ 4
theorem directLarger (ρ : Table) : denote ρ (down 16) ⊢ denote ρ (up 16) := direct ρ 16

end Theseus.Tests.Extraction.Scale
