import SeriesHistory
import SeriesLink
import RemoveMode

namespace Theseus.Tests.SeriesHistory
open Templates InferSeries

theorem fold (xs acc : List Int) :
    xs.foldl (fun seen entry => entry :: seen) acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc]
    rfl

theorem manual : Restore := by
  intro xs
  rw [fold,List.append_nil]

theorem hand (arm : Facts .series) : Linked := install (ordered manual) arm

#print axioms manual
end Theseus.Tests.SeriesHistory
