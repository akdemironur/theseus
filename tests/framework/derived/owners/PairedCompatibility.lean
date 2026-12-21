import PairedOpenAB
import PairedOpenBA
import tests.framework.invoke.Check

/-! Recover the exact earlier caller proposition without installing either
    provider. No equivalence to the old predicate is assumed at other sites. -/
namespace ProjectedScope
open Lean Theseus Theseus.Logic Theseus.Tests DerivedPair Combined Combined.Native

open scoped DerivedPair.Shape
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem original (p : Program) (b : Owner.Names) (ctor : String)
    (r : Shape) (left : r.source = src) (right : r.receiver = dst) (value : r.held = Combined.held)
    (s : r.first ctor = first ctor) (t : r.second ctor = second ctor) (W : Owner.View) :
    r.Provision p b ctor W = Declare p b ctor W := by
  have eq (m out : Memory) :
      InvokeCases.Region.Entered b W m out (src m) (dst m)
        (m.blocks.size + 1) declarations = Started b W m out := by
    apply propext
    constructor <;> intro h <;> cases h <;> constructor <;> assumption
  simp only [Shape.Provision,left,right,value,s,t,eq]
  rfl

def published {p : Program} (d : Source p) :=
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec p d.a.advance d.a.get V →
    ∀ life : Accumulator.Client.Lifetime p d.a V total 4,
    Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops p d.b W → Owner.Client.Active W → Owner.Destroy p d.b.destroy W →
    Declare p d.b d.ctor W → Owner.Client.Complete p 7 19
      [.entered ⟨⟨11,0⟩,0,d.b.destroy⟩,.entered ⟨⟨6,0⟩,0,d.b.destroy⟩]

theorem exactAB : forward.requiresPair ab = published ab := by
  simp only [Shape.requiresPair, original Pair.clientAB ab.b ab.ctor forward rfl rfl rfl rfl rfl]
  rfl

theorem exactBA : reverse.requiresPair ba = published ba := by
  simp only [Shape.requiresPair, original Pair.clientBA ba.b ba.ctor reverse rfl rfl rfl rfl rfl]
  rfl

theorem asBeforeAB : published ab := exactAB.mp AB.caller
theorem asBeforeBA : published ba := exactBA.mp BA.caller

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`CombinedStart,`CombinedMethods,`CombinedTotal,`CombinedDeclare,`CombinedWitness,
      `OwnerBindings,`OwnerProvider,`DerivedCombined,`ReverseOpen,`tests.framework.invoke.Combined] do
    if env.header.moduleNames.contains m then throwError "unexpected provider or client {m}"
  checkPass env [``asBeforeAB] [``Pair.clientBA,``AB.witness] [``AB.caller,``exactAB]
  checkPass env [``asBeforeBA] [``Pair.clientAB,``BA.witness] [``BA.caller,``exactBA]

#print axioms asBeforeAB
#print axioms asBeforeBA
end ProjectedScope
