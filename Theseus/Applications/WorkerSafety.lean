import Theseus.Framework.ParallelResult
import Theseus.Applications.CellNativeLink
import Theseus.Applications.StrideLink

namespace Theseus.Applications
open Framework.Scoped

theorem Protected.Native.safe :
    Protected.Native.client.Guarantees Protected.effect [1,2] 2 :=
  Checked.guarantees Protected.Native.verified rfl rfl

theorem Stride.safe : Stride.client.Guarantees Stride.effect [9,11,13] 13 :=
  Checked.guarantees Stride.verified rfl rfl

namespace Stride
open Library.Concurrent

theorem reject_order {h es u}
    (path : Path program client.config (.boot (initial program)) (.finish h es u)) :
    h.filterMap committed ≠ [11,9,13] := by
  rw [safe.afterJoins path]
  decide

end Stride
end Theseus.Applications
