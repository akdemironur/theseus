import TurnOperation
import ChainCompareManual
import RemoveMode

namespace Theseus.Tests.InferTurn
open Templates Remove

theorem hand (arm : Facts .reverse) : Reverse.Goal :=
  realize manualFrame ChainCompare.byHand arm

theorem explicitBody : Reverse.Goal :=
  hand (assemble .reverse
    (explicitPart (capStart .reverse) (capNext .reverse))
    (explicitPart (fieldsStart .reverse) (fieldsNext .reverse))
    (manualDrop .reverse))

theorem templateBody : Reverse.Goal := hand (direct .reverse)
theorem mathBody : Reverse.Goal := by infer_all .reverse using hand
theorem rankBody : Reverse.Goal := by omit_rank .reverse using hand
theorem invariantBody : Reverse.Goal := by omit_invariant .reverse using hand
theorem fieldsBody : Reverse.Goal := by omit_fields .reverse using hand

theorem explicitMain : ChainCompare.Reverse := ChainCompare.caller explicitBody
theorem templateMain : ChainCompare.Reverse := ChainCompare.caller templateBody
theorem mathMain : ChainCompare.Reverse := ChainCompare.caller mathBody
theorem rankMain : ChainCompare.Reverse := ChainCompare.caller rankBody
theorem invariantMain : ChainCompare.Reverse := ChainCompare.caller invariantBody
theorem fieldsMain : ChainCompare.Reverse := ChainCompare.caller fieldsBody

#print axioms explicitMain
#print axioms templateMain
#print axioms mathMain
#print axioms rankMain
#print axioms invariantMain
#print axioms fieldsMain

end Theseus.Tests.InferTurn
