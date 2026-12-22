import SeriesLink
import SeriesSchedule
import RemoveMode

namespace Theseus.Tests.SeriesClient
open Templates InferSeries

theorem projected (arm : Facts .series) : Linked := install SeriesSchedule.ledger arm
theorem physicalBody : Linked := by infer_all .series using projected
theorem physicalMain : Main := close physicalBody

#print axioms physicalMain
end Theseus.Tests.SeriesClient
