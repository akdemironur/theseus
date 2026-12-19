import Theseus.Library.Ring.Lifetime

namespace Theseus.Library.Ring
open Logic Logic.Indexed

/-- An unrelated local or temporary may expire while the ring stays
live. The attached object and the backing range suffice to restore
the pure liveness facts. Ownership still requires all spatial tickets. -/
def Recover (V : View) (A : Attachment) : Prop :=
  ∀ {f : Fresh} {m n}, A.held f m → Range m f.base n → 0 < n → n ≤ 2^32 →
    V.live f.site n m

end Theseus.Library.Ring
