import StrideManual

namespace Theseus.Tests.StrideClient
open Templates Remove InferStride StrideHistory

theorem explicitBody : Linked :=
  hand (assemble .stride
    (explicitPart (capStart .stride) (capNext .stride))
    (explicitPart (fieldsStart .stride) (fieldsNext .stride))
    (manualDrop .stride))
theorem templateBody : Linked := hand (direct .stride)
theorem mathBody : Linked := by infer_all .stride using hand
theorem rankBody : Linked := by omit_rank .stride using hand
theorem invariantBody : Linked := by omit_invariant .stride using hand
theorem fieldsBody : Linked := by omit_fields .stride using hand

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
end Theseus.Tests.StrideClient
