import Theseus.Applications.QueueLayout

namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Library.Circular Framework
open Framework.RecordPair

variable {p : Program} {f : Fresh} {n : Nat} {i : Info}

theorem installAll (r : Range f.before f.base n) :
    Exec p ctor.fn.body (stage f n 0) (stage f n 4) := by
  apply Construction.sequence
  cpp_pair_member (owner r 0) using (install r .data)
  cpp_pair_member (owner r 1) using (install r .capacity)
  cpp_pair_member (owner r 2) using (install r .head)
  cpp_pair_member (owner r 3) using (install r .count)
  exact .cons Construction.empty .nil

theorem build (link : Header.Linked library p) (type : i.ty = ty)
    (value : Eval p arg f.destination (.ptr f.base) f.destination)
    (count : Eval p cap f.destination (.num n) f.destination)
    (r : Range f.before f.base n) (budget : f.bs.size + 8 ≤ 2^31) :
    Exec p (f.stmt i arg cap) f.before (f.after n) := by
  refine RecordPair.execute (parameters f n) (record.link link) (ctor.link link)
    (Fresh.reserve budget) value count type rfl (Fresh.start r budget)
    rfl rfl rfl rfl rfl rfl (direct r) ?_ rfl rfl rfl rfl (by exact of_decide_eq_true rfl)
    (built := state f n 4) (installAll r) (publish f n) (live r)
  · simp [reserved,Fresh.objects]; omega

end Theseus.Applications.Bounded
