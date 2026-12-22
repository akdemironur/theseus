import StrideHistory
import StrideLink
import RemoveMode

namespace Theseus.Tests.StrideHistory
open Templates InferStride

theorem fold (xs acc : List (Int × Int)) :
    xs.foldl (fun seen entry => entry :: seen) acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc]
    rfl

theorem manual : Restore := by
  intro xs
  rw [fold,List.append_nil]

theorem hand (arm : Facts .stride) : Linked := install (ordered manual) arm

#print axioms manual
end Theseus.Tests.StrideHistory
