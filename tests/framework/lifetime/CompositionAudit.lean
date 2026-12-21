import tests.framework.KernelDeps
import CompositionRuns
import CompositionActive
import CompositionControls

namespace Composition.Audit
open Lean Theseus Tests Logic RollbackTrace Framework Framework.LifetimeComposition
open Library.Recovery Composition.Reachable
set_option maxHeartbeats 6000000

theorem childMain : VerifiedMain child (· = 42) (fun _ => False) :=
  failedChild.verified.main

theorem bodyMain : VerifiedMain body (· = 24) (fun _ => False) :=
  failedBody.verified.main

theorem childIff (w : Word) (o : Outcome) :
    Walk child .all (initial child) w (.final o) ↔ w = childEvents ∧ o = .normal 42 := by
  refine ⟨fun path => failedChild.sameWord path childRun,?_⟩
  rintro ⟨rfl,rfl⟩
  exact childRun

theorem bodyIff (w : Word) (o : Outcome) :
    Walk body .all (initial body) w (.final o) ↔ w = bodyEvents ∧ o = .normal 24 := by
  refine ⟨fun path => failedBody.sameWord path bodyRun,?_⟩
  rintro ⟨rfl,rfl⟩
  exact bodyRun

#print axioms childMain
#print axioms bodyMain
#print axioms childIff
#print axioms bodyIff
#print axioms Fragment.bind
#print axioms Fragment.frame
#print axioms Fragment.continue
#print axioms Fragment.indexed
#print axioms Ordered.realize
#print axioms Sweep.active
#print axioms Sweep.suspended
#print axioms Certified.cut

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let noRun := [`Composition.Reachable,`Composition.Controls,``RollbackTrace.record]
  let one := fun (p other proof main outcome witness trace : Name) => do
    let avoid := other :: noRun
    checkPass env [proof] (avoid ++ [``Certified.verified,``Certified.complete,``Certified.cut,
        ``Failure.Verified,``VerifiedMain]) [p,``LifetimeComposition.Begin.borrow,``Acquire.adopt,
        ``Acquire.fail,``Release.abort,``caught,``freed,``keep,``Sweep.cons,``Boundary.Returned.receive]
    checkPass env [main] avoid [p,proof,``Certified.verified,``Failure.Verified.main]
    checkPass env [outcome] avoid
      [p,proof,``Certified.segment,``Certified.cut,``Ordered.realize,``LifetimeComposition.progress,``Segment.factor,
        ``Fragment.frame,``Retained.preserves,``Boundary.Returned.finish]
    checkPass env [witness] [other,``Certified,``VerifiedMain,proof]
      [p,``RollbackTrace.record_sound]
    checkPass env [trace] [other] [proof,witness,``Certified.sameWord]
  one ``child ``body ``failedChild ``childMain ``childResult ``childRun ``childIff
  one ``body ``child ``failedBody ``bodyMain ``bodyResult ``bodyRun ``bodyIff
  checkPass env [``insideInner] noRun
    [``failedBody,``Certified.cut,``Ordered.single,``Sweep.active,``Sweep.suspended,``Sweep.once]
  checkPass env [``Certified.allPrefixes] noRun [``Certified.segment,``Segment.prefix]

end Composition.Audit
