import OpenUses
import OwnerExpect
import tests.framework.KernelDeps

namespace PublicUses
open Lean Theseus Theseus.Logic Theseus.Tests Owner Owner.Client Owner.Install Owner.Provider

theorem transferLinked : Complete Pair.clientTransferB 12 15 (disposed names src dst) := by
  cpp_client via PublicUses.transfer from [transferOps, singleStart]

theorem recoverLinked : Complete Pair.clientRecoverB 18 26
    expected := by
  cpp_client via PublicUses.recover from [recoverOps, bothStart, legal]

theorem transferMainOK : VerifiedMain Pair.clientTransferB (· = 12) (fun _ => False) :=
  transferLinked.verified

theorem recoverMainOK : VerifiedMain Pair.clientRecoverB (· = 18) (fun _ => False) :=
  recoverLinked.verified

theorem rejectOmission :
    Recovery.event names both ++ disposed names src occupied ≠
      disposed names src occupied := by
  intro eq
  cases congrArg List.head? eq

#print axioms transferLinked
#print axioms recoverLinked
#print axioms transferMainOK
#print axioms recoverMainOK
#print axioms rejectOmission

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let closed := [``Owner.Install.source,``transferred,``recovered,``transferVerified,``recoverVerified,`Owner.Reachable,
    `Theseus.Library.Execution.witness]
  let outside := closed ++ [`Pair,`Owner.Move,`Owner.Provider,`Owner.Native,`Owner.Install,
    `OwnerDestroy,`OwnerReset]
  let shared := [``Start.run,``close,``Use.destroy,``Ops.send,``Ops.read,``Reclaimed]
  checkPass env [``transfer] (`Owner.Client.Recovery :: outside)
    (``Client.transferMain :: ``Client.consume :: ``Empty.check :: shared)
  checkPass env [``recover] (``Client.transferMain :: ``Client.consume :: outside)
    (``Recovery.run :: ``Recovery.retry :: ``Use.reset :: shared)
  let link := [``Pair.b,``Header.Linked,``Move.transferRule,``Provider.getRule,
    ``Provider.destroyIn,``Install.declare,``Indexed.issue_checked,``Complete.verified]
  checkPass env [``transferMainOK] (``Pair.clientRecoverB :: closed)
    (``transferLinked :: ``transfer :: ``Pair.clientTransferB :: ``transferOps :: ``singleStart :: link)
  checkPass env [``recoverMainOK] (``Pair.clientTransferB :: closed)
    (``recoverLinked :: ``recover :: ``Pair.clientRecoverB :: ``recoverOps :: ``bothStart ::
      ``legal :: link)
  logInfo "checked two public rules, starts, installations and independent entry proofs"

end PublicUses
