import Imported
import Theseus.Library.Ring.Observers

open Theseus Theseus.Library.Ring
namespace App

/-- One read-only observer. A live object and its count suffice.
The pointer, backing storage, other metadata and caller frame are arbitrary. -/
def Claim (p : Program) : Prop :=
  shape p.records ringName = some (32, 8, [(0,8),(8,8),(16,8),(24,8),(0,0)]) ∧
  ∀ (m : Memory) (a : Addr) (b : Block) (n : Nat),
    Receiver m a b ringName → Word m b sizeId n →
    Observation p m a symbol (boolean (decide (n = 0)))

end App
