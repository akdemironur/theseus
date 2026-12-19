import Theseus.Library.Unique.Contract

/-! Distinct owners transfer the source and relinquish the old destination.
The same object needs one permission and retains its original resource. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def movedTo (V : View) (γ : GName) (m : Memory) (s d : Site) (h r : Holding) : Ensures :=
  fun e out ev => iprop(⌜e = .value (.loc s.loc) ∧ ev = [] ∧ V.valid out s r ∧
    V.valid out d none ∧ Post m out 5 (fun j => j = s.member ∨ j = d.member) (targetOf h)⌝ ∗
    V.own γ s r ∗ V.own γ d none)

def unchanged (V : View) (γ : GName) (m : Memory) (s : Site) (h : Holding) : Ensures :=
  fun e out ev => iprop(⌜e = .value (.loc s.loc) ∧ ev = [] ∧ V.valid out s h ∧
    Post m out 1 (fun _ => False) none⌝ ∗ V.own γ s h)

def Assign (p : Program) (V : View) : Prop :=
  ∀ γ m s d h r k vs, Object.Ordinary k → V.valid m s h → V.valid m d r →
    m.blocks.size + 5 ≤ 2^31 →
    Invocation γ p assignName [.ptr s.loc,.loc d.loc] m
      iprop(V.own γ s h ∗ V.own γ d r) k vs (movedTo V γ m s d h r)

def SelfAssign (p : Program) (V : View) : Prop :=
  ∀ γ m s h k vs, Object.Ordinary k → V.valid m s h → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p assignName [.ptr s.loc,.loc s.loc] m
      (V.own γ s h) k vs (unchanged V γ m s h)

end Theseus.Library.Unique
