import Theseus.Framework.SaturateGraph
import tests.framework.pure.SaturateReplay

/-! These experiments force the optimizer to reach a fixed point,
validate all registered paths and reproduce the literal replay evidence,
including the measurements of the final equality classes. -/
namespace Theseus.Tests.Islands.Replay
open Framework.Saturate

theorem offsetGraph :
    Graph.propose .offset headLeft headRight = some ⟨15,9,6,headPath⟩ := by decide

theorem sequenceGraph :
    Graph.propose .sequence turnLeft turnRight = some ⟨13,8,5,turnPath⟩ := by decide

theorem offsetEdges : Graph.Witness .offset headLeft headRight ⟨15,9,6,headPath⟩ :=
  Graph.witness offsetGraph

theorem sequenceEdges : Graph.Witness .sequence turnLeft turnRight ⟨13,8,5,turnPath⟩ :=
  Graph.witness sequenceGraph

theorem witnessCosts : headPath.cost = 8 ∧ turnPath.cost = 7 := by decide
theorem offsetExhaustion : (Graph.saturate .offset (Graph.start headLeft headRight) 5).isNone := by decide
theorem sequenceExhaustion : (Graph.saturate .sequence (Graph.start turnLeft turnRight) 4).isNone := by decide

end Theseus.Tests.Islands.Replay
