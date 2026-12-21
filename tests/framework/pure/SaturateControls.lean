import tests.framework.pure.SaturateReplay

namespace Theseus.Tests.Islands.Replay
open Framework.Saturate Library.Circular

-- Every supported kind of congruence and direction can be replayed,
-- but neither root is transportable to the other island.
theorem backwards : Proof.check .offset headRight headLeft (.back headPath) = true := by decide
theorem congruence : Proof.check .sequence (.cons turnLeft) (.cons turnRight)
    (.congr .cons turnPath) = true := by decide
theorem wrongOffsetDomain : Proof.check .sequence headLeft headRight headPath = false := by decide
theorem wrongListDomain : Proof.check .offset turnLeft turnRight turnPath = false := by decide
theorem mixedPath : Proof.check .offset headLeft headRight (.via (.law headLeft) turnPath) = false :=
  by decide

-- Retracing an intermediate equality introduces a repeated vertex even
-- when the overall source and target terms still match.
def assocStep : Proof := .congr .outer (.law (.join (.join .first .one) .second))
def cycle : Proof :=
  .via (.via (.law headLeft) assocStep)
    (.via (.back assocStep) (.congr .outer
      (.via (.law (.join (.join .first .one) .second))
        (.congr (.right .first) (.law (.join .one .second))))))

theorem cyclicEndpoint : cycle.run .offset = some (headLeft,headRight) := by decide
theorem cyclicRejected : Proof.check .offset headLeft headRight cycle = false := by decide

-- An equality at fixed capacity does not justify casting across capacities.
theorem capacityCounterexample : slot 2 (slot 3 2 1) 0 ≠ slot 2 2 (0+1) := by decide
theorem capacitiesDistinct : ¬(2 = (3:Nat)) := by decide

-- The two pure indices agree. A real queue write at that slot changes
-- the lookup, so moving a read across it would produce a false equation.
def prior : Buffer Int := ⟨[17,3,4],3,2,1⟩
theorem priorOffset : slot 3 (slot 3 prior.head 1) 0 = slot 3 prior.head (0+1) :=
  advance 3 (by decide) _ _
theorem staleCells : prior.cells[slot 3 (slot 3 prior.head 1) 0]? ≠
    (prior.append 99).cells[slot 3 prior.head (0+1)]? := by decide

-- Equal payloads cannot justify omitting a link by conflating nodes.
def a : Library.IntList.Node := ⟨2,8⟩
def b : Library.IntList.Node := ⟨7,8⟩
theorem reversedOrder : [a,b].reverse ≠ [a,b] := by decide

end Theseus.Tests.Islands.Replay
