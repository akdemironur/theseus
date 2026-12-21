import DerivedShape
import Theseus.Framework.InvokeClient
import CombinedBindings

/-! Open contracts for a selected lexical scope. The same sites occur in
    local lookup, support, cleanup, unused block accounting and ownership. -/
noncomputable section
namespace DerivedPair.Shape
open Theseus Theseus.Logic Theseus.Logic.Indexed Combined.Native Iris Iris.BI
local bi (IProp CppGF)

def answer (r : Shape) :=
  r.counter.tests.foldl (fun n _ => Accumulator.next n) r.counter.start

def Provision (r : Shape) (p : Program) (b : Owner.Names) (ctor : String) (W : Owner.View) : Prop :=
  ∀ γ m k vs, m.blocks[0]? = some none → m.constantFloor = none → Object.Ordinary k →
    m.blocks.size + declarations ≤ 2^31 →
    Rule γ p (.live (.exec (r.first ctor) :: .exec (r.second ctor) :: k) vs m.enter)
      m.enter iprop(emp) k vs (fun e out ev =>
        iprop(⌜e = .fall ∧ ev = [] ∧ InvokeCases.Region.Entered b W m out
          (r.source m) (r.receiver m) (m.blocks.size+1) declarations⌝ ∗
          W.own γ (r.source m) (r.held m) ∗ W.own γ (r.receiver m) none))

def requiresPair (r : Shape) {p : Program} (d : Source p) :=
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec p d.a.advance d.a.get V →
    ∀ life : Accumulator.Client.Lifetime p d.a V r.counter localCost,
    Combined.Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops p d.b W → Owner.Client.Active W → Owner.Destroy p d.b.destroy W →
    r.Provision p d.b d.ctor W → Owner.Client.Complete p r.answer r.slots (r.history d.b)

end DerivedPair.Shape

namespace ProjectedScope
open Theseus Theseus.Framework DerivedPair Combined.Native

def forward := cpp_select% (decode ab.entry.fn.body)
def reverse := cpp_select% (decode ba.entry.fn.body)

end ProjectedScope
