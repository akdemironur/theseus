import MixOwnerMethod
import Theseus.Framework.SeparationPlan

/-! The positions belong to the original spatial premise, even after
    deletion. The sibling bundle stays opaque regardless of its length. -/
noncomputable section
namespace MixOwner
open Theseus Library.Unique Framework Framework.Separation Logic Iris Iris.BI
local bi (IProp CppGF)

def receiver : Occurrence := ⟨``Demand,[0,0]⟩
def pointee : Occurrence := ⟨``Demand,[0,1]⟩
def others : Occurrence := ⟨``Demand,[1]⟩

def splitGoal : Separation.Target :=
  ⟨.pair (.pair (.leaf receiver) (.leaf pointee)) (.leaf others),
    .leaf receiver,.pair (.leaf others) (.leaf pointee)⟩

def script (index : Nat) : Script :=
  ⟨splitGoal.source,[index],splitGoal.requests,splitGoal.frame⟩

def leaves (H A F : Assertion) : Table := fun o =>
  match o.path with
  | [0,0] => H
  | [0,1] => A
  | _ => F

theorem links (H A F : Assertion) :
    Links (leaves H A F) splitGoal iprop((H ∗ A) ∗ F) H iprop(F ∗ A) :=
  ⟨.pair (.pair (.leaf receiver) (.leaf pointee)) (.leaf others),
    .leaf receiver,.pair (.leaf others) (.leaf pointee)⟩

theorem checked {V : View} {s : Site} {h : Holding} {zs : List Item} : Demand V s h zs := by
  intro γ
  cpp_take_checked (script 0) against splitGoal using
    (links (V.hold γ s (targetOf h)) (asset γ h) (V.items γ zs))

#print axioms links
#print axioms checked
end MixOwner
