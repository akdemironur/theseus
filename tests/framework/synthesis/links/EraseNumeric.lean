import EraseFold
import RemoveMode

namespace Theseus.Tests.InferWipe
open Templates Remove

theorem hand (arm : Facts .erase) : Templates.Erase.Goal :=
  realize EraseHelper.manual arm

theorem explicitBody : Templates.Erase.Goal :=
  hand (assemble .erase
    (explicitPart (capStart .erase) (capNext .erase))
    (explicitPart (fieldsStart .erase) (fieldsNext .erase))
    (manualDrop .erase))

theorem templateBody : Templates.Erase.Goal := hand (direct .erase)
theorem mathBody : Templates.Erase.Goal := by infer_all .erase using hand
theorem rankBody : Templates.Erase.Goal := by omit_rank .erase using hand
theorem invariantBody : Templates.Erase.Goal := by omit_invariant .erase using hand
theorem fieldsBody : Templates.Erase.Goal := by omit_fields .erase using hand

theorem explicitMain : Main := EraseHelper.caller explicitBody
theorem templateMain : Main := EraseHelper.caller templateBody
theorem mathMain : Main := EraseHelper.caller mathBody
theorem rankMain : Main := EraseHelper.caller rankBody
theorem invariantMain : Main := EraseHelper.caller invariantBody
theorem fieldsMain : Main := EraseHelper.caller fieldsBody

#print axioms explicitMain
#print axioms templateMain
#print axioms mathMain
#print axioms rankMain
#print axioms invariantMain
#print axioms fieldsMain

end Theseus.Tests.InferWipe
