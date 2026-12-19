# Borrowing an integer across a guard

The [translation](../Theseus/Logic/Programs.lean) of
[restore.cpp](../tests/fixtures/logic/restore.cpp) retains a
reference member, a by-value member, a nonthrowing destructor, two
post-increments, a throw and a catch by value. The proofs below are
in `Theseus.Logic`. From the repository root run

```sh
lake build Theseus.Logic.RestoreClient
lake build Theseus.Logic.RestoreResults
printf '%s\n' 'import Theseus.Logic.RestoreResults' 'open Theseus.Logic' \
  '#print Guard.AttemptSpec' '#print Guard.attemptPost' \
  '#check Guard.GuardRep.after_write' '#check Guard.GuardRep.exclusive' \
  '#check Guard.attempt_prefix' '#check Guard.attempt_complete' '#check restore_verified' \
  '#check restore_exactly_once' '#check restore_exact' \
  '#print axioms restore_exact' | lake env lean --stdin
```

## The contract

`Guard.attempt_verified : Guard.AttemptSpec` closes the open body proof
`Guard.attempt_iris` with the three independently verified operations.
[GuardSpec.lean](../Theseus/Logic/GuardSpec.lean) defines the contract. In a live
caller, a permission `point γ Guard.x c.generation n` is passed to
`attempt`. It returns the same permission on either exit. `call_frame`
preserves any disjoint Iris assertion on **both** exits.

| Condition | Exit | Additional facts in the postcondition |
|---|---|---|
| `a < b` | `.raised Guard.ex` | The live exception object loads as `n + 1`. |
| `¬ a < b` | `.value (.num (n + 1))` | The operand stack carries the result. |

Both exits record the singleton word `[Guard.event]`. This is an
observation of the step from a live block to a destroying block at
the named destructor dispatch. The constructor registering a future
cleanup produces no such observation.

The body proof assumes `Fits n`, `n < 2147483647`, `Fits a` and
`Fits b`. The gathered operands must be the three actual arguments in
declaration order with the specified residual stack. The continuation
satisfies `escapesCleanup Guard.ex k = false`. This excludes throwing
through a pending cleanup barrier that would result in modeled
termination. The handler in this main satisfies that condition.

The [caller model](../Theseus/Logic/GuardModel.lean) specializes this
RAII proof to the storage layout of the call site. It fixes the
referent at the first non-null block of a four-slot array, allows
arbitrary declaration name, generation and other two blocks, and
has three caller scopes in runtime mode. New blocks fit the machine
limit by construction. Both output memories preserve all caller slots
and scopes, with additional expired slots and, when throwing, the
exception. The proof quantifies over values and the disjoint frame.
Moving the guard to a different caller layout would require a new
layout argument.

## How the permissions move

1. [GuardLifecycle](../Theseus/Logic/GuardLifecycle.lean) checks the
   actual declaration and constructor, both member initializations,
   the destructor body and release. `Guard.Layout` describes an automatic
   guard at an arbitrary block, the reference's target, and the location
   of the saved member. It tracks separate generations for the guard
   and the member. `Guard.ObligationAt` requires a live object, a saved
   integer disjoint from the referent, and one registered cleanup on the
   current scope. `Guard.ObligationAt.fields` proves both member lookups.
   [GuardIris](../Theseus/Logic/GuardIris.lean) combines this fact
   with ownership of the saved member in `Guard.GuardRep`.
   `Guard.GuardRep.exclusive` rules out two owners of that member.
   `Guard.Obligation` and `Guard.guardOwn` specialize these predicates
   to the layout of the translated call.
2. [GuardActions](../Theseus/Logic/GuardActions.lean) derives
   `Guard.ConstructorSpec` and `Guard.DestructorSpec` with the
   [Action](../Theseus/Logic/Action.lean) specialization of the Iris
   triple. `Action.bind` composes known exits, concatenates their
   observations and supplies the live state to the next proof.
   The constructor returns both the caller's permission and the guard.
   The call to `bump` uses only `BumpSpec restore`. The guard and both
   parameter permissions stay in the frame. `Guard.GuardRep.after_write`
   transports the obligation across a change to the external cell.
   Only the caller's separate permission authorizes that change.
3. `Guard.cleanup_path` proves both evaluation orders of the
   comparison. The throw path evaluates both implicit casts, creates
   the exception and retires the younger local before destructor entry.
   The return path preserves the result on the stack through cleanup.
   `Guard.destructor_spec` extracts the pending action from the guard
   with `Triple.inspect`. The destructor writes back the saved integer
   and retires the member before parameter release.
   `Guard.guard_invalidated` proves that the saved permission is
   inconsistent with the resulting world.
4. For every observed prefix from dispatch,
   `Guard.attempt_prefix Guard.attempt_machine` proves that entry is
   still pending, it has happened once and the rest of the call is
   silent, or the caller has already resumed after exactly one entry.
   This applies even when the caller runs forever. For a walk ending
   in a final outcome,
   `Guard.attempt_complete Guard.attempt_machine` factors its history at
   the live caller state, before the handler or the next ordinary
   instruction. The prefix has exactly one entry, the referent already
   loads the original value and both guard slots are tombstones.
   The suffix may include other cleanups.

## All argument orders and the result

[RestoreClient](../Theseus/Logic/RestoreClient.lean) checks the caller
without importing the body proofs. `Arguments.call3` covers the
default step and all indexed permutations. [RestoreMain](../Theseus/Logic/RestoreMain.lean)
proves that the reference can be evaluated before, between or after
the increments. `RestoreClient.own_arguments` first issues the two
permissions at 40 and 0, then `increment_permission` uses `write_point`
for each update. The counter equals two after every order and stays
in the frame across the call. `Guard.attempt_cases` derives the
`exits` postcondition by consequence from `Guard.AttemptSpec`. The
[call rule](../Theseus/Logic/Exits.lean) is applied as
`cpp_exits spec with (point γ counter 0 2)`. The normal goal supplies the
returned value and the exceptional goal supplies the exception object.
Each goal also gives the caller's live memory and observation word.
The two continuations in `RestoreClient.atCall` use `finish_return`
and `finish_catch` from the checked caller module. Both `returned_from`
and `caught_from` use the loads recovered by agreement with the
returned permissions. The catch proof passes the exception load
from the contract to `Arguments.catchInt` after leaving the try scope.
`RestoreClient.calculate` uses the public scalar rules on arbitrary
integer inputs. The two continuations prove the intermediate sum and
each result are representable for the particular returned values.

| Evaluation order by argument index | Arguments `(a,b)` | After cleanup |
|---|---|---|
| 012, 102, 120 | (0,1) | The handler returns 40 + 41 − 2 = 79. |
| 021, 201, 210 | (1,0) | The normal continuation returns 40 + 41 + 2 = 83. |

[RestoreVerified](../Theseus/Logic/RestoreVerified.lean) links the
verified bodies and proves

```lean
theorem restore_verified :
    VerifiedMain restore (fun z => z = 79 ∨ z = 83) (fun _ => False)
theorem restore_exactly_once {w : Word} {o : Outcome}
    (walk : RollbackTrace.Walk restore .all (initial restore) w (.final o)) :
    w = [Guard.event]
theorem restore_only {o : Outcome} (path : OutcomeOf restore o) :
    o = .normal 79 ∨ o = .normal 83
```

The first theorem yields safety on every finite prefix by `adequacy`.
The second uses `closed_post` with an observation-sensitive
postcondition. The third is the final-state corollary of adequacy.
[RestoreResults](../Theseus/Logic/RestoreResults.lean) adds two
[execution witnesses](../Theseus/Logic/Witnesses.lean) for the
converse direction only.

```lean
theorem restore_exact (o : Outcome) :
    OutcomeOf restore o ↔ o = .normal 79 ∨ o = .normal 83
```

No termination theorem is needed for this equivalence.
