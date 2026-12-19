import Theseus.Library.Ring.Lifetime
import Theseus.Library.Ring.Ends
import Theseus.Library.Ring.IteratorCreation

/-! Shared body-independent contracts for the selected ring-span-lite
API. A single view represents the logical contents for all operations. -/
namespace Theseus.Library.Ring

structure API (p : Program) (V : View) (A : Attachment) (I : IteratorView)
    (L : IteratorLifetime I) : Prop extends Spec p V A, Iterators p V I L where
  borrow : ∀ side, BorrowEnd p V side

end Theseus.Library.Ring
