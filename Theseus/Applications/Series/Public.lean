import Theseus.Applications.Series.Interface
import Theseus.Applications.HistoryGuard
import Theseus.Library.Mini.HistoryProgram

namespace Theseus.Applications.Series
open Library.Mini Logic

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem caller {c : Caller.Views} {src : Append.SourceView}
    (ops : Caller.Spec historyProgram c)
    (language : History.Spec historyProgram c.v c.pv src) :
    VerifiedMain historyProgram (· = 19) (fun _ => False) := by cpp_client

theorem branch {c : Caller.Views} {src : Append.SourceView}
    (ops : Caller.Spec historyGuard c)
    (language : History.Spec historyGuard c.v c.pv src) :
    VerifiedMain historyGuard (· = 41) (fun _ => False) := by cpp_client

end Theseus.Applications.Series
