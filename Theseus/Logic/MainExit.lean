import Theseus.Logic.ReturnRules
import Theseus.Logic.WP

/-! A caller supplies the last return with an empty scope and no live
allocations. Some callers still own the heap, others have discharged it.
Neither choice changes the operational return or its postcondition. -/
noncomputable section
namespace Theseus.Logic.MainExit
open Iris Iris.BI
local bi (IProp CppGF)

def reclaimed (m : Memory) := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)
abbrev ending : Code := [.jump .ret,.endCall "main" .int]

variable (resources : GName → Memory → Assertion)

def Finish (p : Program) (γ : GName) (x : Int) (Q : Post) :=
  ∀ (m : Memory) (w : Word), m.scopes = [{}] → reclaimed m →
    iprop(resources γ m ⊢ wp p (.live ending [.num x] m) w Q)

def Complete (p : Program) (x : Int) :=
  ∀ γ Q, Finish resources p γ x Q → iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Q)

theorem verified {p : Program} {x : Int} (run : Complete resources p x) :
    VerifiedMain p (· = x) (fun _ => False) := by
  intro γ
  apply run
  intro out events sc _
  have empty : out.actions = [] := by simp [Memory.actions,sc,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

end Theseus.Logic.MainExit
