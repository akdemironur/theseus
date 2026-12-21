import RegistrationBase

namespace History.Registration.Before

def snapshot : Snapshot := getter_snapshot%

open Theseus Theseus.Library Observers

#cpp_probe_vc Observers.a.expr : ∀ {m : Memory} {s : Accumulator.Site} {n : Int},
  Accumulator.Ready m s n → ReadAt Pair.histBind a m s.loc (.num n)
#cpp_probe_vc History.shifted.expr : ∀ {m : Memory} {s : Unique.Site} {q : Unique.Point},
  OwnerDestroy.Ready m s q → ReadAt Pair.histLayout shifted m s.loc (Unique.ptr q)

theorem readA : ReadA := by
  unfold ReadA
  fail_if_success cpp_apply_vc
  exact Solver.solve (vc := ReadA)

theorem readB : ReadB := by
  unfold ReadB
  fail_if_success cpp_apply_vc
  exact Solver.solve (vc := ReadB)

#print axioms readA
#print axioms readB
end History.Registration.Before
