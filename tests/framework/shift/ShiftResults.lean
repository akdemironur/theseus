import ShiftRoutes
import CombinedWitness

/-! Only this stage admits the execution witnesses. Each all-choice
proof already supplies its own resource and lifetime accounting. -/
namespace ShiftResults
open Theseus Logic RollbackTrace Combined

structure Observed (p : Program) : Prop where
  safe : NormalResult p 7
  outcomes : ∀ o, OutcomeOf p o ↔ o = .normal 7
  traces : ∀ w o, Walk p .all (initial p) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7
  storage : AllocationTrace.Projection p .all (initial p) Reachable.storage (.final (.normal 7))

theorem certify {p : Program} (proof : Owner.Client.Complete p 7 19 Reachable.entries)
    (witness : Walk p .all (initial p) Reachable.entries (.final (.normal 7)))
    (alloc : AllocationTrace.Projection p .all (initial p) Reachable.storage (.final (.normal 7))) :
    Observed p := by
  refine ⟨proof.verified.normal,fun o => ⟨proof.verified.only,?_⟩,
    fun w o => ⟨proof.observes,?_⟩,alloc⟩
  · rintro rfl
    exact ⟨_,witness.reaches,.done⟩
  · rintro ⟨rfl,rfl⟩
    exact witness

theorem prefixBA : Observed Pair.clientBA :=
  certify ShiftRoutes.prefixBA Reachable.walkBA Reachable.storageBA
theorem prefixAB : Observed Pair.clientAB :=
  certify ShiftRoutes.prefixAB Reachable.walkAB Reachable.storageAB

theorem manualBA : Observed Pair.clientBA :=
  certify ShiftRoutes.manualBA Reachable.walkBA Reachable.storageBA
theorem manualAB : Observed Pair.clientAB :=
  certify ShiftRoutes.manualAB Reachable.walkAB Reachable.storageAB

theorem stableBA : Observed Pair.clientBA :=
  certify ShiftRoutes.stableBA Reachable.walkBA Reachable.storageBA
theorem stableAB : Observed Pair.clientAB :=
  certify ShiftRoutes.stableAB Reachable.walkAB Reachable.storageAB

theorem transportBA : Observed Pair.clientBA :=
  certify ShiftRoutes.transportBA Reachable.walkBA Reachable.storageBA
theorem transportAB : Observed Pair.clientAB :=
  certify ShiftRoutes.transportAB Reachable.walkAB Reachable.storageAB

theorem sameTrace {p q : Program} (left : Observed p) (right : Observed q) (w : Word) (o : Outcome) :
    Walk p .all (initial p) w (.final o) ↔ Walk q .all (initial q) w (.final o) :=
  (left.traces w o).trans (right.traces w o).symm

theorem rejectReversed {p : Program} (checked : Observed p) (o : Outcome) :
    ¬ Walk p .all (initial p) Reachable.entries.reverse (.final o) := by
  intro path
  have wrong : (6 : Nat) = 11 :=
    congrArg (fun w => match w.head? with
      | some (.entered d) => d.1.1
      | _ => 0) ((checked.traces _ _).mp path).1
  contradiction

#print axioms certify
#print axioms prefixBA
#print axioms prefixAB
#print axioms manualBA
#print axioms manualAB
#print axioms stableBA
#print axioms stableAB
#print axioms transportBA
#print axioms transportAB
#print axioms sameTrace
#print axioms rejectReversed
end ShiftResults
