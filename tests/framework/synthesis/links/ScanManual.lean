import ScanHistory

namespace Theseus.Tests.Skipped

theorem append (xs acc : List Int) :
    xs.foldl (fun front x => x :: front) acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc]
    rfl

theorem manual : Restore := by
  intro xs
  rw [append,List.append_nil]

#print axioms manual

end Theseus.Tests.Skipped
