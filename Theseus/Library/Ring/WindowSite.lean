import Theseus.Library.Ring.WindowGuards
import Theseus.Library.Ring.CallerSites

namespace Theseus.Library.Ring.Client

set_option maxRecDepth 8192 in
theorem entryWindowBody : Entry window windowFile 3 (Window.tail windowFile) := rfl

end Theseus.Library.Ring.Client
