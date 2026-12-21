import tests.framework.AuditModules
import FailureChecks
import FailureControls

namespace FailureAudit
open Lean Theseus Tests Framework Framework.Buffer Framework.Buffer.Mutable
open Discovery Failure DiscoveryControls

example : Mutable.Contract Strength.program "_Z6expandPii"
    (Scalar.layoutOf Strength.Affine.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 715827882) 4
    (fun xs k a v => outside allCells xs k a ∧ a = xs ∧ v = .num (3 * xs.length)) :=
  Strength.Affine.correct

#print axioms removed
#print axioms shrinking
#print axioms stable
#print axioms retain
#print axioms refutations
#print axioms inductiveBasis
#print axioms completeExit
#print axioms neverLost
#print axioms stoppedPruning
#print axioms secondRemoval

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let source := [``Strength.program, ``Strength.Affine.selected]
  let diagnostics := [`Theseus.Framework.Buffer.Discovery.Failure,
    `DiscoveryControls, `Theseus.Tests.FailureControls]
  checkPass env [``Strength.Affine.correct] diagnostics
    (source ++ [``Runs.discover, ``Mutable.implement, ``Runs.localWrite,
      ``Runs.increase, ``Runs.returnInt, ``WellFounded.induction])
  let independent := [``Strength.Affine.correct, ``Strength.Affine.inferred,
    ``Runs.discover, `Theseus.Tests.FailureControls]
  checkPass env [``refutations] independent
    (source ++ [``Flow.discover, ``refute, ``search_sound, ``entry, ``Failure.step, ``Failure.finish])
  checkPass env [``inductiveBasis, ``completeExit] (``Failure.search :: ``Failure.check :: independent)
    (source ++ [``Flow.discover, ``Failure.Applies, ``Failure.InductiveRows])
  checkPass env [``neverLost, ``stoppedPruning, ``secondRemoval] independent
    (source ++ [``retain, ``stable, ``removed, ``inductiveBasis])
  checkModules env [`Theseus.Framework.DiscoverFailure, `FailureChecks, `FailureControls]
    [``Strength.Affine.correct, ``Strength.Affine.inferred, ``Runs.discover]
    [``DiscoveryControls.origin, ``allBranches, ``allExits, ``fixed, ``firstRound, ``DiscoveryControls.budget,
     ``FailureControls.unknown, ``FailureControls.malformed, ``FailureControls.intact]
  logInfo "Checked the selected contract, branch projection, elimination and independent universal basis"

end FailureAudit
