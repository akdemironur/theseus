import Theseus.Logic.ManySpec
import Theseus.Logic.Programs

namespace Theseus.Logic

/-- The reference may name an arbitrary initialized single-cell int.
The invocation interface is independent of argument evaluation order. -/
def Many : Prop :=
  ∀ (i : Info) (order : List Nat) (args : Stack) (k : Code) (vs : Stack)
    (m : Memory) (a : Addr) (b : Block) (n count : Int),
    gather order args = ([.loc a, .num count], vs) →
    HasInt m a b n → b.cells = (∅ : Std.TreeMap Nat Value).insert 0 (.num n) →
    m.blocks.size < 2^31 →
    Fits n → 0 ≤ count → count ≤ 2147483647 → Fits (n + count) →
    To bumpMany (.live (.invoke i "_Z9bump_manyRii" order :: k) args m)
      (.live k (.num (n + count) :: vs) (manyOut m a b (n + count)))

end Theseus.Logic
