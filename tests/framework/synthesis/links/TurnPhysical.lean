import TurnOperation
import TurnTrace
import ChainCompareManual
import RemoveMode

namespace Theseus.Tests.InferTurn
open Templates

theorem inferredFrame : FrameLaw := by
  intro m s xs h
  exact effect h

theorem applyPhysical (arm : Facts .reverse) : Reverse.Goal :=
  realize inferredFrame ChainCompare.byHand arm

theorem physicalBody : Reverse.Goal := by infer_all .reverse using applyPhysical
theorem physicalMain : ChainCompare.Reverse := ChainCompare.caller physicalBody

#print axioms effect
#print axioms physicalBody
#print axioms physicalMain
#print axioms preserve
#print axioms missingReceiver
#print axioms staleGeneration
#print axioms underpaid

end Theseus.Tests.InferTurn
