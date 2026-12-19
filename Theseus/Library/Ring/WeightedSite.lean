import Theseus.Library.Ring.WeightedSource
import Theseus.Library.Ring.CallerSites

namespace Theseus.Library.Ring.Client

set_option maxRecDepth 8192 in
theorem entryWeightedBody : Entry weighted weightedFile 4 (Weighted.tail weightedFile) := rfl

end Theseus.Library.Ring.Client
