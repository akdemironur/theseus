import DerivedShape
import Theseus.Framework.InvokeClient
import CombinedBindings

/-! Derive the budget, observation and ordered destructor entries from the selected
    caller. Use the public constructor contract directly at its declared head. -/
namespace ReversePair
open Theseus Theseus.Framework DerivedPair Combined Combined.Native
open scoped DerivedPair.Shape

def expected (s : Shape) :=
  s.counter.tests.foldl (fun n _ => Accumulator.next n) s.counter.start

def requirements (s : Shape) {p : Program} (d : Source p) :=
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec p d.a.advance d.a.get V →
    ∀ life : Accumulator.Client.Lifetime p d.a V s.counter localCost,
    Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops p d.b W → Owner.Client.Active W → Owner.Destroy p d.b.destroy W →
    Declare p d.b d.ctor W → Owner.Client.Complete p (expected s) s.slots (s.history d.b)

def projection := cpp_select% (decode ba.entry.fn.body)

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_invoke Client consumer (Pair.ba, Pair.clientBA, "main", 512) :
  requirements projection ba => expected projection

#print axioms Client.caller
#print axioms Client.lookup
#print axioms Client.linked
#print axioms Client.witness

end ReversePair
