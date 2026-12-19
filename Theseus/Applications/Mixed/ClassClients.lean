import Theseus.Applications.Mixed.ClassModels
import Theseus.Library.IntList.WithValue
import Theseus.Library.Unique.WithValue

namespace Theseus.Applications.Mixed
open Framework.Automatic Library

theorem fromList {V : Class.Realization Chains.shape}
    (storage : WithInt IntList.withValue (Class.table V))
    (start : Class.DefaultCtor IntList.withValue V)
    (change : Class.IntCall IntList.withValue V Chains.insert)
    (test : Class.Query IntList.withValue V Chains.vacant) :
    Complete IntList.withValue 41 := by
  cpp_client

theorem fromOwner {V : Class.Realization Owner.shape}
    (storage : WithInt Unique.withValue (Class.table V))
    (start : Class.DefaultCtor Unique.withValue V)
    (test : Class.Query Unique.withValue V Owner.target) :
    Complete Unique.withValue 42 := by
  cpp_client

end Theseus.Applications.Mixed
