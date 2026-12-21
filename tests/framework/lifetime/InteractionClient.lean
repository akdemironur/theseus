import GrowthClient
import GrowthProvider
import InteractionCleanup

/-! Open the existing wrappers at two theorem parameters. The caller
and the provider assembly below the cut keep their native statement.
The operation and retirement proofs are supplied at the actual header
link. Every resulting value is checked as a new Lean theorem. -/
namespace GrowthReplay.InteractionClient
open Lean Meta

set_option maxHeartbeats 6000000 in
run_meta do
  let applyAt := fun (old name : Name) (args : Array Expr)
      (inputs : List (Name × Expr)) => do
    let .thmInfo th ← getConstInfo old | throwError "expected theorem {old}"
    unless th.levelParams.isEmpty && th.all == [old] do
      throwError "unsupported wrapper {old}"
    let deps := th.value.getUsedConstants
    for (source,_) in inputs do
      unless deps.contains source do throwError "missing application of {source} in {old}"
    let body := th.value.replace fun e => do
      let .const source [] := e | none
      inputs.lookup source
    let type ← mkForallFVars args th.type
    let value ← mkLambdaFVars args body
    for (source,_) in inputs do
      if value.getUsedConstants.contains source then
        throwError "old dependency {source} remains in {name}"
    addDecl (.thmDecl {name, type, value, levelParams := []})
    let .thmInfo actual ← getConstInfo name | throwError "missing checked proof {name}"
    unless actual.type.equal type && actual.value.equal value do
      throwError "wrapper changed at {name}"
  withLocalDeclD `grow (← getConstInfo ``GrowthReplay.execute).type fun grow => do
    withLocalDeclD `drop (← getConstInfo ``GrowthReplay.retire).type fun drop => do
      let wrap := `GrowthReplay.InteractionClient.wrapper
      let push := `GrowthReplay.InteractionClient.push
      let reserve := `GrowthReplay.InteractionClient.reserve
      let release := `GrowthReplay.InteractionClient.release
      let factory := `GrowthReplay.InteractionClient.factory
      applyAt ``GrowthReplay.inWrapper wrap #[grow] [(``GrowthReplay.execute,grow)]
      let through := [(``GrowthReplay.inWrapper,mkApp (mkConst wrap) grow)]
      applyAt ``GrowthReplay.push push #[grow] through
      applyAt ``GrowthReplay.reserve reserve #[grow] through
      applyAt ``GrowthReplay.destructor release #[drop] [(``GrowthReplay.retire,drop)]
      applyAt ``GrowthReplay.install factory #[grow,drop]
        [(``GrowthReplay.push,mkApp (mkConst push) grow),
         (``GrowthReplay.reserve,mkApp (mkConst reserve) grow),
         (``GrowthReplay.destructor,mkApp (mkConst release) drop)]

open Theseus Library.Mini InteractionCleanup

def Method := ∀ {p : Program}, Header.Linked library p → Operation p
def Cleanup := ∀ {p : Program}, Header.Linked library p → Retire p

theorem install (operation : Method) (finish : Cleanup) {p : Program}
    (link : Header.Linked library p) : Caller.Spec p views := by
  refine @factory ?_ ?_ p link
  · intro target m s q b n last i order stack vs k bound
    exact @operation target bound m s q b n last i order stack vs k
  · intro target m s q b k vs bound
    exact @finish target bound m s q b k vs

theorem complete (operation : Method) (finish : Cleanup) : Caller.Complete program 42 :=
  runClient (install operation finish linked)

#print axioms wrapper
#print axioms push
#print axioms reserve
#print axioms release
#print axioms factory
#print axioms install
#print axioms complete
end GrowthReplay.InteractionClient
