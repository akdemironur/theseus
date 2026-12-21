import tests.framework.invoke.Check
import tests.framework.invoke.InstallUnique
import tests.framework.invoke.InstallQueue
import tests.framework.invoke.Award
import tests.framework.invoke.Erase

/-! These checks run after both the provider-free workers and actual
installation. No negative fixture can supply an automatic proof. -/
namespace InvokeCases.Controls
open Lean Theseus Theseus.Tests Theseus.Framework Theseus.Logic

private theorem wrong {p : Program} {m n : Int} (observed : OutcomeOf p (.normal m))
    (differs : m ≠ n) : ¬ VerifiedMain p (· = n) (fun _ => False) := by
  intro claim
  exact differs (Outcome.normal.inj (VerifiedMain.only claim observed))

theorem wrongAward : ¬ VerifiedMain Library.Tutorial.program (· = 39) (fun _ => False) :=
  wrong Award.witness (by decide)
theorem wrongErase : ¬ VerifiedMain erase (· = 18) (fun _ => False) :=
  wrong Erase.witness (by decide)
theorem wrongQueue : ¬ VerifiedMain Library.Queue.clientA (· = 1) (fun _ => False) :=
  wrong Queue.witness (by decide)
theorem wrongUnique : ¬ VerifiedMain Library.Unique.programB (· = 10) (fun _ => False) :=
  wrong Unique.witness (by decide)

open Library.Tutorial in
theorem stale (link : Header.Linked library p) : Spec p := by
  fail_if_success cpp_invoke_body Unique.selected using link with none
  fail_if_success cpp_invoke_body Award.selected using link with (some (Invoke.suffix 0))
  cpp_invoke_body Award.selected using link with none

theorem badInvariant (link : Header.Linked (Invoke.beforeMain erase) p) : clear p := by
  fail_if_success cpp_invoke_body Erase.selected using link with none
  fail_if_success cpp_invoke_body Erase.selected using link with (some (Invoke.suffix 1))
  cpp_invoke_body Erase.selected using link with (some (Invoke.suffix 0))

open Library.Unique Applications.Owner in
theorem missingProviders : Spec programB representation := by
  fail_if_success cpp_supply Unique.body in programB using Unique.linked from
    [Theseus.Applications.OwnerBasic,Theseus.Applications.OwnerMove]
  exact Unique.installed

/- Replacing the checked operation with an earlier proof, or crossing
the private installation boundary at the open caller, must be detected. -/
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (root,forbidden) in [(``Applications.Owner.giveUp,``Applications.Owner.release),
      (``Applications.Bounded.push,``Applications.Bounded.accept),
      (``Queue.verified,``Queue.installed),(``Unique.verified,``Unique.installed)] do
    let found ← try
      checkPass env [root] [forbidden] []
      pure false
    catch e =>
      pure ((← e.toMessageData.toString).contains "depends on forbidden")
    unless found do throwError "leak control failed at {root}"

end InvokeCases.Controls
