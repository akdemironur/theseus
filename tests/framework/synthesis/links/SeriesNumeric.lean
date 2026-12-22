import SeriesManual

namespace Theseus.Tests.SeriesClient
open Templates Remove InferSeries SeriesHistory

theorem explicitBody : Linked :=
  hand (assemble .series
    (explicitPart (capStart .series) (capNext .series))
    (explicitPart (fieldsStart .series) (fieldsNext .series))
    (manualDrop .series))
theorem templateBody : Linked := hand (direct .series)
theorem mathBody : Linked := by infer_all .series using hand
theorem rankBody : Linked := by omit_rank .series using hand
theorem invariantBody : Linked := by omit_invariant .series using hand
theorem fieldsBody : Linked := by omit_fields .series using hand

theorem explicitMain : Main := close explicitBody
theorem templateMain : Main := close templateBody
theorem mathMain : Main := close mathBody
theorem rankMain : Main := close rankBody
theorem invariantMain : Main := close invariantBody
theorem fieldsMain : Main := close fieldsBody

#print axioms explicitMain
#print axioms templateMain
#print axioms mathMain
#print axioms rankMain
#print axioms invariantMain
#print axioms fieldsMain
end Theseus.Tests.SeriesClient
