import Link
import Witness
import tests.framework.KernelDeps

namespace Stress
open Lean Theseus Logic Tests Framework RollbackTrace Framework.LifetimeComposition

theorem exactTrace (w : Word) (o : Outcome) :
    Walk program .all (initial program) w (.final o) ↔ w = events ∧ o = .normal 24 := by
  refine ⟨fun path => unique path witness,?_⟩
  rintro ⟨rfl,rfl⟩
  exact witness

theorem reachable : OutcomeOf program (.normal 24) := ⟨_,witness.reaches,.done⟩

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 24 :=
  ⟨linked.1.only,fun h => h.symm ▸ reachable⟩

theorem wrong : ¬VerifiedMain program (· = 25) (fun _ => False) := by
  intro bad
  exact (by decide : (24 : Int) ≠ 25) (Outcome.normal.inj (bad.only reachable))

theorem wrongOrder : ¬Walk program .all (initial program) reordered (.final (.normal 24)) := by
  intro path
  exact (by decide +kernel : reordered ≠ events) ((exactTrace _ _).mp path).1

#print axioms caller
#print axioms header
#print axioms linked
#print axioms safe
#print axioms unique
#print axioms witness
#print axioms exactTrace
#print axioms reachable
#print axioms exactResult
#print axioms wrong
#print axioms wrongOrder

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let oracle := [``witness,``events,``record,``Theseus.run,`Theseus.Library.Recovery,`Composition.failedBody]
  checkPass env [``caller] (oracle ++ [``library,``Certified.complete,``Certified.verified])
    [``program,``LifetimeComposition.Begin.borrow,``Acquire.adopt,``Acquire.fail,``Release.abort,
     ``Composition.publish,``Composition.caught,``Composition.keep,``Composition.freed,``Sweep.cons,
     ``Leaf.explicit,``Boundary.Returned.receive]
  checkPass env [``linked] oracle [``library,``program,``header,``caller,``Certified.complete,
    ``Certified.verified,``Failure.Verified.main]
  checkPass env [``safe] oracle [``linked,``adequacy]
  checkPass env [``unique] oracle [``caller,``Certified.cut,``Segment.factor,``Boundary.Returned.finish]
  checkPass env [``witness] [``library,``caller,``linked,``Certified,``VerifiedMain]
    [``program,``events,``RollbackTrace.record_sound]
  checkPass env [``exactTrace] [] [``witness,``unique]
  checkPass env [``exactResult] [] [``linked,``reachable]
  checkPass env [``wrong] [``linked] [``witness]
  checkPass env [``wrongOrder] [] [``exactTrace,``reordered]

end Stress
