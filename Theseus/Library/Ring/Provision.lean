import Theseus.Library.Ring.API
import Theseus.Library.Ring.RecoveryContract

namespace Theseus.Library.Ring.Client

/-- Both hand clients consume the same interface. Recover allows the
caller to end unrelated lifetimes while retaining the borrow. -/
structure Provided (p : Program) (V : View) (A : Attachment) (I : IteratorView)
    (L : IteratorLifetime I) : Prop where
  operations : API p V A I L
  recover : Recover V A

end Theseus.Library.Ring.Client
