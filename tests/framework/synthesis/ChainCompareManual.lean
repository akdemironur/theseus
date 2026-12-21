import ChainCompareLaw

namespace Theseus.Tests.ChainCompare
open Framework.Segments Logic Logic.Indexed Library.IntList ChainView AuxiliaryCases

theorem carry (xs : List Node) (b : Addr) (ys : Batch) :
    relink shape b ys xs = shape.rows xs.reverse b ++ ys := by
  induction xs generalizing b ys with
  | nil => rfl
  | cons x xs ih =>
    rw [relink,ih,List.reverse_cons,shape.rows_append,Shape.rows,Shape.front,Shape.front,
      Shape.rows,List.append_nil,List.append_assoc]

theorem byHand : Law := by
  intro γ xs b
  rw [carry,List.append_nil]

#print axioms carry
#print axioms byHand
end Theseus.Tests.ChainCompare
