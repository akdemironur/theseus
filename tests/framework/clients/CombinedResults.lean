import CombinedRealization
import CombinedWitness

/-! The same observable specification for the two linked programs.
    Concrete allocation projections are existential witnesses. -/
namespace Combined
open Theseus Theseus.Logic Theseus.RollbackTrace Install

theorem exactAB (o : Outcome) : OutcomeOf Pair.clientAB o ↔ o = .normal 7 :=
  ⟨verifiedAB.only,fun eq => eq.symm ▸ Reachable.ab⟩

theorem walkAB_iff (w : Word) (o : Outcome) :
    Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨traceAB,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkAB

theorem exactBA (o : Outcome) : OutcomeOf Pair.clientBA o ↔ o = .normal 7 :=
  ⟨verifiedBA.only,fun eq => eq.symm ▸ Reachable.ba⟩

theorem walkBA_iff (w : Word) (o : Outcome) :
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨traceBA,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkBA

theorem sameWalk (w : Word) (o : Outcome) :
    Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) ↔
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) :=
  (walkAB_iff w o).trans (walkBA_iff w o).symm

theorem rejectReversed :
    ¬ Walk Pair.clientAB .all (initial Pair.clientAB) Reachable.entries.reverse
      (.final (.normal 7)) := by
  intro path
  have wrong : (6 : Nat) = 11 :=
    congrArg (fun w => match w.head? with
      | some (.entered d) => d.1.1
      | _ => 0) (traceAB path).1
  contradiction

theorem rejectOld :
    ¬ VerifiedMain Pair.clientBA (· = 6) (fun _ => False) :=
  fun bad => (by decide : (7 : Int) ≠ 6) (Outcome.normal.inj (bad.only Reachable.ba))

theorem rejectExtraSlot (m : Memory) (f : String) :
    ¬ Started Owner.Provider.names (Owner.Move.view f) m
      {done m f with blocks := (done m f).blocks.push none} := by
  intro bad
  have wrong := bad.size
  simp [Install.size] at wrong

#print axioms exactAB
#print axioms exactBA
#print axioms walkAB_iff
#print axioms walkBA_iff
#print axioms sameWalk
#print axioms rejectReversed
#print axioms rejectOld
#print axioms rejectExtraSlot

end Combined
