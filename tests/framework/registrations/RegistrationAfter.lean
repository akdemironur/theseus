import RegistrationBase
import RegistrationImport

namespace History.Registration.After

def snapshot : Snapshot := getter_snapshot%

open Theseus Theseus.Library Observers

#cpp_probe_vc Observers.a.expr : ∀ {m : Memory} {s : Accumulator.Site} {n : Int},
  Accumulator.Ready m s n → ReadAt Pair.histBind a m s.loc (.num n)
#cpp_probe_vc History.shifted.expr : ∀ {m : Memory} {s : Unique.Site} {q : Unique.Point},
  OwnerDestroy.Ready m s q → ReadAt Pair.histLayout shifted m s.loc (Unique.ptr q)

theorem readA : ReadA := by unfold ReadA; cpp_apply_vc
theorem readB : ReadB := by unfold ReadB; cpp_apply_vc
theorem viaA : ReadA := Solver.solve (vc := ReadA)
theorem viaB : ReadB := Solver.solve (vc := ReadB)

theorem observeA {m : Memory} {s : Accumulator.Site} {n : Int}
    (h : Accumulator.Ready m s n) :
    Method.Observation Pair.histBind m s.loc getBind.key .none (.num n) :=
  chosenA.observe h.direct rfl (readA h)

theorem observeB {m : Memory} {s : Unique.Site} {q : Unique.Point}
    (h : OwnerDestroy.Ready m s q) :
    Method.Observation Pair.histLayout m s.loc getLayout.key .none (Unique.ptr q) :=
  chosenB.observe (directB h) rfl (readB h)

#print axioms readA
#print axioms readB
#print axioms viaA
#print axioms viaB
#print axioms observeA
#print axioms observeB
end History.Registration.After
