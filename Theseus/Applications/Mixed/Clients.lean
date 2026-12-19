import Theseus.Applications.Mixed.Register
import Theseus.Library.IntList.WithValue
import Theseus.Library.Unique.WithValue

namespace Theseus.Applications.Mixed
open Framework.Automatic Library

set_option maxHeartbeats 25000000 in
theorem waiting {V : IntList.View}
    (storage : WithInt IntList.withValue (Lists.table V))
    (start : IntList.Construct IntList.withValue V)
    (calls : IntList.Invoke IntList.withValue V) : Complete IntList.withValue 41 := by
  cpp_client

set_option maxHeartbeats 25000000 in
theorem token {V : Unique.View}
    (storage : WithInt Unique.withValue (Owner.table V))
    (start : Unique.Empty Unique.withValue V)
    (calls : Unique.Get Unique.withValue V) : Complete Unique.withValue 42 := by
  cpp_client

end Theseus.Applications.Mixed
