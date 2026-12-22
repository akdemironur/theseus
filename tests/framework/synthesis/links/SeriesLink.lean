import SeriesCaller
import SeriesInstall

namespace Theseus.Tests.SeriesClient
open SeriesInput Logic

theorem linked : Header.Linked RecurrenceSource.program program := by
  constructor <;> first | rfl | decide

def Main := VerifiedMain program (· = 74) (fun _ => False)
theorem close (operation : InferSeries.Linked) : Main :=
  caller (operation linked)

#print axioms linked
#print axioms close
end Theseus.Tests.SeriesClient
