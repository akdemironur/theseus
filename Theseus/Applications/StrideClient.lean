import Theseus.Applications.StrideRuntime
import Theseus.Applications.StrideContract

namespace Theseus.Applications.Stride
open Framework

theorem caller (spec : Operation program "stride" effect) : client.Correct effect (· = 13) := by
  cpp_client

end Theseus.Applications.Stride
