import tests.framework.invoke.Check
import tests.framework.invoke.InstallScopeCombined

namespace InvokeCases
open Lean Theseus Theseus.Logic Theseus.Tests DerivedPair Combined Combined.Native ProjectedScope
open scoped DerivedPair.Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

#cpp_result CombinedAB (Pair.ab,Pair.clientAB,7,"main")
#cpp_expect CombinedAB.caller : forward.requiresPair ab
#cpp_expect CombinedAB.installed : Owner.Client.Complete Pair.clientAB 7 19
  [.entered ⟨⟨11,0⟩,0,ab.b.destroy⟩,.entered ⟨⟨6,0⟩,0,ab.b.destroy⟩]

/-- Check the earlier proposition independently. The constructor predicates
    package the same obligations in different structures. -/
private theorem compatible (W : Owner.View) :
    forward.Provision Pair.clientAB ab.b ab.ctor W = Declare Pair.clientAB ab.b ab.ctor W := by
  have eq (m out : Memory) :
      Region.Entered ab.b W m out (src m) (dst m)
        (m.blocks.size + 1) declarations = Started ab.b W m out := by
    apply propext
    constructor <;> intro h <;> cases h <;> constructor <;> assumption
  simp only [Shape.Provision,show forward.source = src from rfl,
    show forward.receiver = dst from rfl,show forward.held = Combined.held from rfl,
    show forward.first ab.ctor = first ab.ctor from rfl,
    show forward.second ab.ctor = second ab.ctor from rfl,eq]
  rfl

theorem sameContract : forward.requiresPair ab =
    (∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
      Accumulator.Spec Pair.clientAB ab.a.advance ab.a.get V →
      ∀ life : Accumulator.Client.Lifetime Pair.clientAB ab.a V total 4,
      Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
      Owner.Client.Ops Pair.clientAB ab.b W → Owner.Client.Active W →
      Owner.Destroy Pair.clientAB ab.b.destroy W →
      Declare Pair.clientAB ab.b ab.ctor W → Owner.Client.Complete Pair.clientAB 7 19
        [.entered ⟨⟨11,0⟩,0,ab.b.destroy⟩,.entered ⟨⟨6,0⟩,0,ab.b.destroy⟩]) := by
  simp only [Shape.requiresPair, compatible]
  rfl

theorem selected :
    decode ab.entry.fn.body = .ok forward ∧
    ab.entry.fn.body = forward.body ab.a ab.b ab.ctor ∧
    CombinedAB.selected.fn = ab.entry.fn := ⟨rfl,rfl,rfl⟩

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`CombinedStart,`CombinedFacts,`CombinedIssue,`CombinedDeclare,`CombinedRealization,
      `CombinedTotal,`CombinedOpen,`CombinedLinks,`CombinedWitness,`DerivedCombined,`ReverseOpen,
      `tests.framework.invoke.Combined,`tests.framework.invoke.InstallCombined,
      `PairedOpenAB,`PairedOpenBA,`PairedLink,`PairedCompatibility,`PairedCompare] do
    if env.header.moduleNames.contains m then throwError "unexpected import {m}"
  let old := [`Combined.Started,`Combined.Declare,`Combined.src,`Combined.dst,`Combined.total,
    `Combined.test,`Combined.first,`Combined.second,`Combined.held,`Combined.main,`Combined.move,
    `Combined.inner,`Combined.Native.abChecked,`Combined.Native.baChecked]
  let banned := old ++ [`Combined.verify,`Combined.nested,`Combined.cleanup,`Combined.observe,
    `Combined.advance,`Combined.Native.clientAB,`Combined.Install.completeAB,`Combined.Install.verifiedAB,
    `Combined.Reachable,`Combined.exactAB,`Accumulator.Client.verify,`Owner.Client.transferMain,
    ``Pair.clientBA,``Pair.ba,``ProjectedScope.reverse]
  let providers := [``Install.specAB,``Outer.lifeAB,``Outer.stableAB,``Outer.zeroAB,``provideAB,
    ``Install.destroyAB,``Owner.Native.combinedAB,``LinkedShift.destroy,``Framework.Transport.method]
  Check.verify env `InvokeCases.CombinedAB banned (``CombinedAB.installed :: providers) false
  checkModules env [`tests.framework.invoke.ScopeCombined,`tests.framework.invoke.InstallScopeCombined,
    `tests.framework.invoke.Cursor,`tests.framework.invoke.PairScope,`tests.framework.invoke.Region]
    banned [``CombinedAB.caller,``CombinedAB.safe]
  checkPass env [``CombinedAB.caller] (banned ++
    [`Owner.Provider,`Owner.Move,`Owner.Native,`Combined.Install,`Accumulator.concrete,
     `ProjectedScope.Outer,``provideAB,``CombinedAB.witness,``Library.Execution.witness])
    [``forward,``Shape.Provision,``Shape.history,``Shape.cursor,``Sequence.interleave,``Sequence.update,
      ``Sequence.observe,``Region.run,``Region.close,``Region.retire,``Owner.Client.send,
      ``Accumulator.Spec.advance,``Accumulator.Spec.get]
  checkPass env [``CombinedAB.installed] (banned ++ [``CombinedAB.witness,``Library.Execution.witness])
    (providers ++ [``CombinedAB.caller,``Shape.issue,``Shape.provision,``Outer.lifetime,``Outer.retire])
  checkPass env [``selected] banned [``CombinedAB.selected,``decode,``forward]
  checkPass env [``sameContract] [``CombinedAB.caller,``CombinedAB.installed,``Pair.clientBA]
    [``Shape.requiresPair,``compatible,``Combined.Declare,``Combined.total]

end InvokeCases
