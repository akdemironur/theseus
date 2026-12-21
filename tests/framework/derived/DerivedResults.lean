import DerivedLink
import OwnerSafety
import CombinedWitness
import tests.framework.invoke.Check

/-! Compare every terminating path with the independent trace. Neither the
    original open client nor a completed combined theorem is imported. -/
namespace DerivedPair
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.RollbackTrace Combined

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

#cpp_result Consumer (Pair.ab,Pair.clientAB,7,"main")
#cpp_expect Consumer.installed : Owner.Client.Complete Pair.clientAB 7 19 Reachable.entries

theorem allPaths {w : Word} {o : Outcome} (path : Walk Pair.clientAB .all (initial Pair.clientAB) w
    (.final o)) : w = Reachable.entries ∧ o = .normal 7 :=
  Consumer.installed.observes path

theorem traces (w : Word) (o : Outcome) :
    Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) ↔
      w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨allPaths,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkAB

theorem rejectReversal :
    ¬ Owner.Client.Complete Pair.clientAB 7 19 Reachable.entries.reverse := by
  intro claim
  have wrong := (claim.observes Reachable.walkAB).1
  exact (by decide : Reachable.entries ≠ Reachable.entries.reverse) wrong

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`DerivedCompare,`tests.framework.invoke.Combined,`tests.framework.invoke.InstallCombined,
      `CombinedRealization,`CombinedResults] do
    if env.header.moduleNames.contains m then throwError "unexpected client: {m}"
  let banned := [`InvokeCases.CombinedAB,`Combined.verify,`Combined.Native.clientAB,
    `Combined.Install.completeAB,`Combined.Install.verifiedAB,`Combined.exactAB,`Combined.Reachable]
  InvokeCases.Check.verify env `DerivedPair.Consumer banned
    [``Consumer.installed,``Install.specAB,``Install.lifeAB,``Install.stableAB,``constructors,
     ``Install.declareAB,``Owner.Native.combinedAB,``Install.destroyAB,``LinkedShift.destroy,
     ``Framework.Transport.method] false
  checkPass env [``allPaths] [``Reachable.walkAB,``Consumer.witness,``record]
    [``Consumer.installed,``Owner.Client.Complete.observes,``closed_post]

#print axioms allPaths
#print axioms traces
#print axioms rejectReversal

end DerivedPair
