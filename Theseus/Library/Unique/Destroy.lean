import Theseus.Library.Unique.Contract

/-! An automatic object's destructor records entry and retires its
complete footprint. The same continuation rule applies during unwind. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def entry (s : Site) : Word := [.entered ⟨s.loc,0,dtorName⟩]

def Destroy (p : Program) (V : View) : Prop :=
  ∀ γ m s h k vs, V.valid m s h → m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.destroy dtorName (.loc s.loc) :: k) vs m) m (V.own γ s h) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = entry s ∧ Destroyed s (targetOf h) m out⌝))

end Theseus.Library.Unique
