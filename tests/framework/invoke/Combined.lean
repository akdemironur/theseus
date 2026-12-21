import Theseus.Framework.InvokeClient
import tests.framework.invoke.Compose
import CombinedBindings

namespace InvokeCases
open Theseus Theseus.Logic Combined Combined.Native

def entries (b : Owner.Names) : Word :=
  [.entered ⟨⟨11,0⟩,0,b.destroy⟩,.entered ⟨⟨6,0⟩,0,b.destroy⟩]

def contract {p : Program} (d : Source p) :=
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec p d.a.advance d.a.get V →
    ∀ life : Accumulator.Client.Lifetime p d.a V total 4,
    Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops p d.b W → Owner.Client.Active W → Owner.Destroy p d.b.destroy W →
    Declare p d.b d.ctor W → Owner.Client.Complete p 7 19 (entries d.b)

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_invoke CombinedAB consumer (Pair.ab, Pair.clientAB, "main", 512) : contract ab => 7

end InvokeCases
