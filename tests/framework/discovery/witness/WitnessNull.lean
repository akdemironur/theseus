import Theseus.Framework.EmptyMode
import WeightResult
import FillResult

namespace Witnessed.Nullable
set_option maxHeartbeats 850000
cpp_allow_empty Witnessed.Weight as weight
cpp_allow_empty Witnessed.Fill as fill
#print axioms weight
#print axioms fill
end Witnessed.Nullable
