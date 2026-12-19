import Theseus.Library.Ring.WeightedLoop
import Theseus.Library.Ring.CallerSites

/-! A source equality for the whole weighted loop. The end expression
binds via a NoOp qualification conversion before materialization. -/
namespace Theseus.Library.Ring.Client

set_option maxRecDepth 5000 in
theorem traversalWeighted :
    (body weighted).drop 5 =
      traversal weightedFile :: (body weighted).drop 6 := rfl

theorem weighted_end_qualified :
    IteratorResult.temporary (.past true) (loc weightedFile 9 41)
        (self (loc weightedFile 9 41) "d17" false) ≠
      IteratorResult.temporary (.past false) (loc weightedFile 9 41)
        (self (loc weightedFile 9 41) "d17" false) := by
  intro eq
  cases eq

end Theseus.Library.Ring.Client
