import BridgeLink
import OwnerSafety
import CombinedWitness
import tests.framework.invoke.Check

/-! The external execution appears only downstream of installation. Check
    the full published contract and both directions of trace agreement. -/
namespace DerivedPair
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.RollbackTrace Combined Combined.Native

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

#cpp_result Consumer (Pair.ab,Pair.clientAB,7,"main")
#cpp_expect Consumer.caller :
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec Pair.clientAB ab.a.advance ab.a.get V →
    ∀ life : Accumulator.Client.Lifetime Pair.clientAB ab.a V total 4,
    Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops Pair.clientAB ab.b W → Owner.Client.Active W →
    Owner.Destroy Pair.clientAB ab.b.destroy W →
    Declare Pair.clientAB ab.b ab.ctor W → Owner.Client.Complete Pair.clientAB 7 19
      [.entered ⟨⟨11,0⟩,0,ab.b.destroy⟩,.entered ⟨⟨6,0⟩,0,ab.b.destroy⟩]
#cpp_expect Consumer.installed : Owner.Client.Complete Pair.clientAB 7 19 Reachable.entries

namespace Bridge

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
  for m in [`DerivedProvider,`DerivedLink,`DerivedResults,`DerivedCompare,`BridgeControls,
      `tests.framework.invoke.Combined,`tests.framework.invoke.InstallCombined,
      `CombinedRealization,`CombinedResults] do
    if env.header.moduleNames.contains m then throwError "unexpected client or adapter {m}"
  let banned := [`InvokeCases.CombinedAB,`Combined.verify,`Combined.Native.clientAB,
    `Combined.Install.completeAB,`Combined.Install.verifiedAB,`Combined.exactAB,`Combined.Reachable,
    `DerivedPair.constructors,`ContractBridge,``Pair.clientBA,``Pair.ba]
  InvokeCases.Check.verify env `DerivedPair.Consumer banned
    [``Consumer.installed,``Install.specAB,``Install.lifeAB,``Install.stableAB,
     ``Install.declareAB,``Owner.Native.combinedAB,``Install.destroyAB,``LinkedShift.destroy,
     ``Framework.Transport.method] false
  checkPass env [``Consumer.caller] [`Combined.Install,`Owner.Native,`Owner.Provider,
    `Accumulator.concrete,``Combined.Declare] [``Shape.requireOwners,``Combined.Started,
      ``Shape.history,``InvokeCases.Sequence.interleave,``InvokeCases.Region.close]
  checkPass env [``allPaths] [``Reachable.walkAB,``Consumer.witness,``record]
    [``Consumer.installed,``Owner.Client.Complete.observes,``closed_post]

#print axioms allPaths
#print axioms traces
#print axioms rejectReversal

end Bridge
end DerivedPair
