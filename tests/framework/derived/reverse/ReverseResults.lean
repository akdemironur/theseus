import ReverseLink
import OwnerSafety
import CombinedWitness
import tests.framework.invoke.Check

/-! The independent witness enters only after the proof of Complete.
    Test the public claim without using projected counts or event names. -/
namespace ReversePair
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.RollbackTrace Combined Combined.Native

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

#cpp_result Client (Pair.ba,Pair.clientBA,7,"main")
#cpp_expect Client.caller :
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec Pair.clientBA ba.a.advance ba.a.get V →
    ∀ life : Accumulator.Client.Lifetime Pair.clientBA ba.a V total 4,
    Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops Pair.clientBA ba.b W → Owner.Client.Active W →
    Owner.Destroy Pair.clientBA ba.b.destroy W →
    Declare Pair.clientBA ba.b ba.ctor W → Owner.Client.Complete Pair.clientBA 7 19
      [.entered ⟨⟨11,0⟩,0,ba.b.destroy⟩,.entered ⟨⟨6,0⟩,0,ba.b.destroy⟩]
#cpp_expect Client.installed : Owner.Client.Complete Pair.clientBA 7 19 Reachable.entries

theorem selected : DerivedPair.decode ba.entry.fn.body = .ok projection ∧
    ba.entry.fn.body = projection.body ba.a ba.b ba.ctor ∧
    Client.selected.fn = ba.entry.fn ∧
    Pair.clientBA.funcs[6]? = some ba.advance.fn ∧
    Pair.clientBA.funcs[1]? = some ba.destroy.fn := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem allPaths {w : Word} {o : Outcome}
    (path : Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o)) :
    w = Reachable.entries ∧ o = .normal 7 :=
  Client.installed.observes path

theorem traces (w : Word) (o : Outcome) :
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) ↔
      w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨allPaths,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkBA

theorem rejectReversal :
    ¬ Owner.Client.Complete Pair.clientBA 7 19 Reachable.entries.reverse := by
  intro claim
  exact (by decide : Reachable.entries ≠ Reachable.entries.reverse)
    (claim.observes Reachable.walkBA).1

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`DerivedCombined,`DerivedProvider,`DerivedLink,`DerivedResults,`DerivedCompare,
      `BridgeLink,`BridgeMode,`ReverseControls,`tests.framework.invoke.Combined,
      `tests.framework.invoke.InstallCombined,`CombinedRealization,`CombinedResults] do
    if env.header.moduleNames.contains m then throwError "unexpected worker {m}"
  let banned := [`InvokeCases.CombinedAB,`Combined.verify,`Combined.Native.clientBA,
    `Combined.Install.completeBA,`Combined.Install.verifiedBA,`Combined.exactBA,
    `Combined.Reachable,``Pair.clientAB,``Pair.ab,``Install.specAB,``Install.destroyAB]
  let providers := [``Install.specBA,``Install.lifeBA,``Install.stableBA,``Install.zeroBA,
    ``Install.declareBA,``Owner.Native.combinedBA,``Install.destroyBA,``Install.advanceBA,
    ``Transported.advance,``LinkedShift.toBA,``Framework.Transport.method]
  InvokeCases.Check.verify env `ReversePair.Client banned (``Client.installed :: providers) false
  checkModules env [`ReverseOpen] (banned ++ [`Combined.Install,`Owner.Native,`Owner.Provider,
      `Accumulator.concrete]) [``Client.caller,``Client.linked,``Client.lookup,``Client.witness]
  checkModules env [`ReverseLink] banned providers
  checkPass env [``Client.caller] [``Client.witness,``Library.Execution.witness]
    [``requirements,``Combined.Declare,``Combined.Started,``DerivedPair.Shape.history,
     ``InvokeCases.Sequence.interleave,``InvokeCases.Region.close,``InvokeCases.Sequence.observe]
  checkPass env [``allPaths] [``Reachable.walkBA,``Client.witness,``record]
    [``Client.installed,``Owner.Client.Complete.observes,``closed_post]
  checkPass env [``traces] [``Reachable.walkAB] [``allPaths,``Reachable.walkBA]
  checkPass env [``selected,``rejectReversal] [``Reachable.walkAB] [``Reachable.walkBA,``Client.selected]

#print axioms selected
#print axioms allPaths
#print axioms traces
#print axioms rejectReversal
end ReversePair
