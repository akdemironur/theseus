import SeriesHistory
import SeriesLink
import RemoveMode
import Theseus.Framework.AuxiliaryMode

namespace Theseus.Tests.SeriesClient
open Templates InferSeries SeriesHistory

theorem generated : Restore := by
  intro xs
  fail_if_success cpp_aux_lookup
  cpp_aux

theorem withLog (arm : Facts .series) : Linked := install (ordered generated) arm
theorem assistedBody : Linked := by infer_all .series using withLog
theorem assistedMain : Main := close assistedBody

#print axioms generated
#print axioms assistedMain
end Theseus.Tests.SeriesClient
