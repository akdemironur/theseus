import Theseus.Logic.GuardActions
import Theseus.Logic.RestoreClient
import Theseus.Logic.Link

/-! Closing the restore translation unit. The proof of the caller is
separate from every implementation and from the reachability witnesses. -/
namespace Theseus.Logic

namespace Guard

/-- Use with attempt_complete to split any completed machine walk at the
restored caller state, before the caller executes another instruction. -/
theorem attempt_machine : Attempt := attempt_body restore_bump

theorem attempt_verified : AttemptSpec := by
  have ctor := Linked.empty.extend (fun _ => constructor_spec constructor_body)
  have dtor := ctor.extend (fun _ => destructor_spec destructor_body)
  have bump := dtor.extend (fun _ => bump_spec restore_bump)
  exact bump.close (fun env => attempt_iris env.1.1.2 env.1.2 env.2)

end Guard

theorem restore_verified :
    VerifiedMain restore (fun z => z = 79 ∨ z = 83) (fun _ => False) :=
  restore_client Guard.attempt_verified

theorem restore_exactly_once {w : Word} {o : Outcome}
    (walk : RollbackTrace.Walk restore .all (initial restore) w (.final o)) :
    w = [Guard.event] :=
  restore_entries Guard.attempt_verified walk

theorem restore_only {o : Outcome} (path : OutcomeOf restore o) :
    o = .normal 79 ∨ o = .normal 83 := by
  have result := restore_verified.outcome path
  cases o with
  | normal n => exact Or.imp (congrArg Outcome.normal) (congrArg Outcome.normal) result
  | _ => exact False.elim result

end Theseus.Logic
