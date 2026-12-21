import AuxiliaryCases

/-! Both consumers need the ordered batch assertion at the actual address.
The reversal finishes at null. A checksum cut can finish at another node. -/
namespace Theseus.Tests.ChainCompare
open Iris Logic Logic.Indexed Library.IntList ChainView AuxiliaryCases

def Law := ∀ (γ : GName) (xs : List Node) (b : Addr),
  tickets γ (relink shape b [] xs) = tickets γ (shape.rows xs.reverse b)

end Theseus.Tests.ChainCompare
