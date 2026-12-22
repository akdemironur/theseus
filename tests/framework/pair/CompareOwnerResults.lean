import CompareObservable
import CompareOwnerManual
import OwnerSafety
import OwnerWitness

namespace Owner.Baseline
open Theseus Logic RollbackTrace Client Provider Install

abbrev Result (p : Program) (z : Int) (slots : Nat) (events : Word) :=
  Pair.Observed p (Complete p z slots events) z events

theorem finish {p : Program} {z : Int} {slots : Nat} {events : Word}
    (run : Complete p z slots events) (witness : OutcomeOf p (.normal z)) :
    Result p z slots events :=
  Pair.observe run run.verified run.observes witness

theorem transferD : Result Pair.clientTransferB 12 15 (disposed names src dst) :=
  finish Install.transferred Reachable.transfer
theorem transferM : Result Pair.clientTransferB 12 15 (disposed names src dst) :=
  finish transferred Reachable.transfer
theorem recoverD : Result Pair.clientRecoverB 18 26
    (Recovery.event names both ++ disposed names src occupied) :=
  finish Install.recovered Reachable.recover
theorem recoverM : Result Pair.clientRecoverB 18 26
    (Recovery.event names both ++ disposed names src occupied) :=
  finish recovered Reachable.recover

#print axioms finish
#print axioms transferD
#print axioms transferM
#print axioms recoverD
#print axioms recoverM
end Owner.Baseline
