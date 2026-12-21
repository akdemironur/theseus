import tests.framework.invoke.InstallCombined
import tests.framework.invoke.Reach
import tests.framework.AuditModules
import OwnerSafety

/-! Controls for order, the exact slot claim and the contract-only
worker. The previous client proof is never imported. -/
namespace InvokeCases.Controls
open Lean Theseus Theseus.Logic Theseus.Tests Combined Combined.Native

theorem reversed : ¬ Owner.Client.Complete Pair.clientAB 7 19 (Reach.expected.reverse) := by
  intro claim
  have eq := (claim.observes Reach.order).1
  have bad : (11 : Nat) = 6 :=
    congrArg (fun w => match w with
      | .entered e :: _ => e.addr.block
      | _ => 0) eq
  contradiction

theorem order {w : Word} {o : Outcome}
    (path : RollbackTrace.Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o)) :
    w = Reach.expected ∧ o = .normal 7 :=
  CombinedAB.installed.observes path

set_option maxHeartbeats 5000000 in
theorem rejectWrong {S : Type} {V : Accumulator.View S} {W : Owner.View}
    (ops : Accumulator.Spec Pair.clientAB ab.a.advance ab.a.get V)
    (life : Accumulator.Client.Lifetime Pair.clientAB ab.a V total 4)
    (stable : Stable V) (zero : life.installed.blocks[0]? = some none)
    (rt : life.installed.constantFloor = none)
    (other : Owner.Client.Ops Pair.clientAB ab.b W) (active : Owner.Client.Active W)
    (drop : Owner.Destroy Pair.clientAB ab.b.destroy W)
    (declare : Declare Pair.clientAB ab.b ab.ctor W) :
    Owner.Client.Complete Pair.clientAB 7 19 (entries ab.b) := by
  fail_if_success
    have bad : Owner.Client.Complete Pair.clientAB 7 18 (entries ab.b) := by cpp_client
  fail_if_success
    have bad : Owner.Client.Complete Pair.clientAB 7 19 (entries ab.b) := by
      clear zero
      cpp_client
  fail_if_success
    have bad : Owner.Client.Complete Pair.clientAB 7 19 (entries ab.b) := by
      clear drop
      cpp_client
  exact CombinedAB.caller ops life stable zero rt other active drop declare

set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env [`tests.framework.invoke.Reach]
    [`Owner,`Combined,`Accumulator,`InvokeCases.CombinedAB,``VerifiedMain]
    [``Pair.clientAB,``RollbackTrace.record_sound]
  checkPass env [``order] [`InvokeCases.Reach.order,``RollbackTrace.record]
    [``CombinedAB.installed,``Owner.Client.Complete.observes,``closed_post]

end InvokeCases.Controls
