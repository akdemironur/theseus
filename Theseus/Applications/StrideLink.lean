import Theseus.Applications.StrideClient
import Theseus.Applications.StrideImplementation

namespace Theseus.Applications.Stride

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : client.Correct effect (· = 13) := caller (implementation linked)

end Theseus.Applications.Stride
