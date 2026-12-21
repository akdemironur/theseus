import DerivedShape
import Theseus.Framework.InvokeClient
import CombinedBindings

/-! Open proof. The native query supplies keys, the program supplies the
    local names and history parameters, and the constructor contract still
    includes the original Started predicate. No provider is installed here. -/
noncomputable section
namespace DerivedPair
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Combined.Native
open Iris Iris.BI
local bi (IProp CppGF)

namespace Shape

def result (r : Shape) := r.counter.tests.foldl (fun n _ => Accumulator.next n) r.counter.start

def requireOwners (r : Shape) (p : Program) (b : Owner.Names) (ctor : String) (W : Owner.View) : Prop :=
  ∀ γ m k vs, m.blocks[0]? = some none → m.constantFloor = none → Object.Ordinary k →
    m.blocks.size + declarations ≤ 2^31 →
    Rule γ p (.live (.exec (r.first ctor) :: .exec (r.second ctor) :: k) vs m.enter)
      m.enter iprop(emp) k vs (fun e out ev =>
        iprop(⌜e = .fall ∧ ev = [] ∧ Combined.Started b W m out⌝ ∗
          W.own γ (r.source m) (r.held m) ∗ W.own γ (r.receiver m) none))

def contract (r : Shape) {p : Program} (d : Source p) :=
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec p d.a.advance d.a.get V →
    ∀ life : Accumulator.Client.Lifetime p d.a V r.counter localCost,
    Combined.Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops p d.b W → Owner.Client.Active W → Owner.Destroy p d.b.destroy W →
    r.requireOwners p d.b d.ctor W → Owner.Client.Complete p r.result r.slots (r.history d.b)

end Shape

def projected := cpp_select% (decode ab.entry.fn.body)

theorem selected : decode ab.entry.fn.body = .ok projected ∧
    ab.entry.fn.body = projected.body ab.a ab.b ab.ctor := ⟨rfl,rfl⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_invoke Consumer consumer (Pair.ab, Pair.clientAB, "main", 512) :
  projected.contract ab => projected.result

#print axioms selected
#print axioms Consumer.caller
#print axioms Consumer.lookup
#print axioms Consumer.linked
#print axioms Consumer.witness

end DerivedPair
