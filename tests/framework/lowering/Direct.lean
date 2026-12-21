import tests.framework.lowering.Select
import Theseus.Framework.LowerProof

/-! The direct arm discharges body correspondence by reducing the two
complete selected functions. It does not use the certificate readers. -/
namespace Theseus.Tests.Lowering.Direct
open Framework Framework.Lower

def start (fn : Func) (m : Memory) : State :=
  .live [.exec fn.body,.endCall fn.name fn.result] [] m

theorem sumBody : sumDef.fn = sum.emit := rfl
theorem findBody : findDef.fn = find.emit := rfl

theorem sumSimulation {n : Nat} {m : Memory} {out : Config} (h : Flat m)
    (path : Prefix n (sum.entry m) out) :
    Steps program .all n (start sumDef.fn m) out.image ∧
    Ledger.Walk program .all (start sumDef.fn m) [] out.image := by
  rw [sumBody]
  have sim := path.simulate program h
  exact ⟨sim.1,sim.2.1⟩

theorem findSimulation {n : Nat} {m : Memory} {out : Config} (h : Flat m)
    (path : Prefix n (find.entry m) out) :
    Steps program .all n (start findDef.fn m) out.image ∧
    Ledger.Walk program .all (start findDef.fn m) [] out.image := by
  rw [findBody]
  have sim := path.simulate program h
  exact ⟨sim.1,sim.2.1⟩

end Theseus.Tests.Lowering.Direct
