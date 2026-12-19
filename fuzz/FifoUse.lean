import FifoOpen

namespace Campaign
open Theseus Theseus.Library

theorem caller {V : Queue.View} (spec : Queue.CertifiedSpec program V) :
    job.Correct V := by cpp_client

end Campaign
