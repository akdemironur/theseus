import Theseus.Interface.Induction

namespace InvariantTest
open Theseus.Induction

-- The only allowed input counts from 0 to 1. The unreachable head 2
-- still matters to the exit obligation.
def loop : Problem Bool Nat where
  allowed x := x
  start _ := 0
  guard _ n := n == 0
  next _ n := n + 1
  post _ n := n == 1

def never : Candidate Bool Nat := fun _ _ => false
def zero : Candidate Bool Nat := fun _ n => n == 0
def anyHead : Candidate Bool Nat := fun _ _ => true
def within : Candidate Bool Nat := fun _ n => decide (n ≤ 1)
def reachable := [(true, 0), (true, 1)]
def samples := [(false, 2), (true, 0), (true, 1), (true, 2)]

example : find? loop never [] = none := by decide
example : find? loop never [(false, 0)] = none := by decide
example : find? loop never samples = some (1, .entry) := by decide
example : find? loop zero samples = some (1, .step) := by decide
example : find? loop anyHead samples = some (3, .exit) := by decide

cpp_check_invariant entryFails for loop with never on samples
cpp_check_invariant stepFails for loop with zero on samples
cpp_check_invariant missed for loop with anyHead on reachable
cpp_check_invariant exitFails for loop with anyHead on samples
cpp_check_invariant noFailure for loop with within on samples

example : ¬ Valid loop never := entryFails
example : ¬ Valid loop zero := stepFails
example : ¬ Valid loop anyHead := exitFails
example (j) (ok : Valid loop j) : j true 2 = false := exitFails.exclude j ok

-- The successful step from 0 to 1 must be kept in a repair. A failure
-- of preservation alone cannot justify excluding the predecessor.
example (j) (ok : Valid loop j) : j true 0 = true := ok.entry true rfl
run_cmd do
  for name in [`InvariantTest.stepFails.exclude, `InvariantTest.missed, `InvariantTest.noFailure] do
    if (← Lean.getEnv).contains name then throwError "unexpected certificate {name}"

end InvariantTest
