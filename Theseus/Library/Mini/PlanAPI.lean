import Theseus.Library.Mini.PlanContract
import Theseus.Library.Method
import Theseus.Library.Catch
import Theseus.Logic.Invocation

/-! Public specification of the two failure hooks. Both transfer the
plan back to the caller. At zero the caller also receives the live
integer exception. The only other slot consumed is a retired receiver. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace Charge

def post (c : Charge) (V : PlanView) (γ : GName) (m : Memory) (q : Plan) (b : Budget) :
    Ensures := fun e out word =>
  if b.left c = 0 then
    iprop(⌜e = .raised (Catch.object (m.blocks.size+1)) ∧ word = [] ∧
        out = Dynamic.install (Method.padded m 1) (Dynamic.Rollback.errorBlock c.code) ∧ V.live q out⌝ ∗
      V.own γ q b ∗ Catch.rights γ (m.blocks.size+1) c.code)
  else
    iprop(⌜e = .value .unit ∧ word = [] ∧ V.live q out ∧ Changes m out 1 q.owns⌝ ∗
      V.own γ q (b.spend c))

def Call (p : Program) (V : PlanView) (c : Charge) : Prop :=
  ∀ {γ m q b k vs}, V.live q m → Budget.Legal b →
    dispatchPhase m (.loc q.loc) k = .loc q.loc →
    m.blocks.size + 1 ≤ 2^31 →
    (b.left c = 0 → m.blocks.size + 2 ≤ 2^31 ∧
      escapesCleanup (Catch.object (m.blocks.size+1)) k = false) →
    Invocation γ p c.name [.ptr q.loc] m (V.own γ q b) k vs (c.post V γ m q b)

end Charge
end Theseus.Library.Mini
