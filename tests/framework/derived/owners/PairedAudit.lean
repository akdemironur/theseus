import PairedLink
import OwnerSafety
import CombinedWitness
import tests.framework.invoke.Check

/-! Independent expectations and dependencies. Only this stage uses
    the fixed allocation and destruction observations. -/
namespace ProjectedScope
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.RollbackTrace
open Combined Combined.Native DerivedPair
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

#cpp_result AB (Pair.ab,Pair.clientAB,7,"main")
#cpp_result BA (Pair.ba,Pair.clientBA,7,"main")
#cpp_expect AB.installed : Owner.Client.Complete Pair.clientAB 7 19 Reachable.entries
#cpp_expect BA.installed : Owner.Client.Complete Pair.clientBA 7 19 Reachable.entries

theorem selectedAB :
    decode ab.entry.fn.body = .ok forward ∧
    ab.entry.fn.body = forward.body ab.a ab.b ab.ctor ∧
    Pair.clientAB.funcs[19]? = some AB.selected.fn ∧ AB.selected.fn = ab.entry.fn ∧
    Pair.clientAB.funcs[14]? = some ab.adopt.fn ∧
    Pair.clientAB.records[3]? = some pointerAB.layout.record :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selectedBA :
    decode ba.entry.fn.body = .ok reverse ∧
    ba.entry.fn.body = reverse.body ba.a ba.b ba.ctor ∧
    Pair.clientBA.funcs[19]? = some BA.selected.fn ∧ BA.selected.fn = ba.entry.fn ∧
    Pair.clientBA.funcs[0]? = some ba.adopt.fn ∧
    Pair.clientBA.records[0]? = some pointerBA.layout.record :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {w : Word} {o : Outcome}

theorem allAB (h : Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o)) :
    w = forward.history ab.b ∧ o = .normal 7 := AB.installed.observes h

theorem allBA (h : Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o)) :
    w = reverse.history ba.b ∧ o = .normal 7 := BA.installed.observes h

theorem pathsAB : Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨allAB,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkAB

theorem pathsBA : Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨allBA,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkBA

theorem same : Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) ↔
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) :=
  pathsAB.trans pathsBA.symm

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`CombinedStart,`CombinedFacts,`CombinedIssue,`CombinedDeclare,`CombinedRealization,
      `CombinedTotal,`CombinedOpen,`CombinedLinks,`DerivedCombined,`ReverseOpen,`DerivedCompare,`BridgeLink,
      `PairedCompatibility,`PairedControls,`tests.framework.invoke.Combined] do
    if env.header.moduleNames.contains m then throwError "unexpected import {m}"
  let former := [`Combined.verify,`Combined.Started,`Combined.Declare,`Combined.src,`Combined.dst,
      `Combined.total,`Combined.test,`Combined.first,`Combined.second,`Combined.held,`Combined.main,`Combined.move,`Combined.inner,
      `Combined.Native.abChecked,`Combined.Native.baChecked,`InvokeCases.CombinedAB,`Combined.Reachable]
  let openBlock := former ++ [`Combined.Install,`Owner.Native,`Owner.Provider,`Owner.Move,
      `Accumulator.concrete,``Library.Execution.witness]
  let shared := [``Shape.Provision,``Shape.history,``Shape.cursor,``InvokeCases.Region.Entered,
      ``InvokeCases.Sequence.interleave,``InvokeCases.Sequence.update,``InvokeCases.Sequence.observe,
      ``InvokeCases.Region.close,``InvokeCases.Region.run,``InvokeCases.Region.retire,``Owner.Client.send]
  let binding := [``Shape.inputOf,``Shape.provision,``Shape.started,``Shape.run,``Shape.issue,
      ``Shape.retired,``Shape.payloadSlot,``Shape.construct,``Framework.Destination.Constructor.select,
      ``Framework.Destination.build,``Framework.Destination.pointerInput,``Library.Dynamic.new_scalar]
  let forbidAB := [``Pair.clientBA,``Pair.ba,`ProjectedScope.BA] ++ former
  let forbidBA := [``Pair.clientAB,``Pair.ab,`ProjectedScope.AB] ++ former
  checkPass env [``AB.caller] (forbidAB ++ openBlock ++ [``AB.witness]) (``forward :: shared)
  checkPass env [``BA.caller] (forbidBA ++ openBlock ++ [``BA.witness]) (``reverse :: shared)
  checkPass env [``Install.observerBA] forbidBA [``Install.getBA,``Framework.Definition.link,
    ``Header.Linked,``Library.Method.observe]
  checkPass env [``provideAB] forbidAB (``pointerAB :: binding)
  checkPass env [``provideBA] forbidBA (``pointerBA :: binding)
  checkModules env [`PairedStart,`PairedIssue,`PairedFacts,`PairedProvider,`PairedBinding]
    former binding
  let life := [``Outer.lifetime,``Outer.Preserves.leave,``Outer.issue,``Outer.retire,
    ``Framework.Construction.execute,``Accumulator.Client.Single.normalize,
    ``Accumulator.Client.Single.covered,``Framework.Transport.Shift.involution]
  checkPass env [``Outer.lifeAB] forbidAB (``Outer.aligned :: ``Outer.memberAB :: ``forward :: life)
  checkPass env [``Outer.lifeBA] forbidBA (``Outer.shifted :: ``Outer.memberBA :: ``reverse :: life)
  checkModules env [`OuterMap,`OuterRetire,`OuterLife,`OuterBinding] former
    (``Outer.Preserves.frame :: ``Outer.identity :: life)
  let needAB := [``Install.specAB,``Outer.lifeAB,``Outer.stableAB,``Outer.zeroAB,``provideAB,
    ``Owner.Native.combinedAB,``Install.destroyAB,``LinkedShift.destroy,``Framework.Transport.method]
  let needBA := [``Install.specBA,``Outer.lifeBA,``Outer.stableBA,``Outer.zeroBA,``provideBA,
    ``Owner.Native.combinedBA,``Install.destroyBA,``Install.observerBA,
    ``Transported.advance,``Framework.Transport.method]
  let probes := [``AB.witness,``BA.witness,``record,``Library.Execution.witness]
  checkPass env [``AB.installed] (forbidAB ++ probes) (``AB.caller :: needAB)
  checkPass env [``BA.installed] (forbidBA ++ probes) (``BA.caller :: needBA)
  InvokeCases.Check.verify env `ProjectedScope.AB forbidAB (``AB.installed :: needAB) false
  InvokeCases.Check.verify env `ProjectedScope.BA forbidBA (``BA.installed :: needBA) false
  checkPass env [``allAB] (forbidAB ++ probes) [``AB.installed,``Owner.Client.Complete.observes,``closed_post]
  checkPass env [``allBA] (forbidBA ++ probes) [``BA.installed,``Owner.Client.Complete.observes,``closed_post]
  checkPass env [``same] [``AB.witness,``BA.witness]
    [``allAB,``allBA,``Reachable.walkAB,``Reachable.walkBA]
  checkPass env [``selectedAB,``selectedBA] (probes ++ former) [``AB.selected,``BA.selected,``decode]

#print axioms selectedAB
#print axioms selectedBA
#print axioms provideAB
#print axioms provideBA
#print axioms AB.caller
#print axioms BA.caller
#print axioms AB.installed
#print axioms BA.installed
#print axioms same
end ProjectedScope
