import BridgeLink

/-! Inspect the actual installer term. Exercise mutations downstream of
    the link, in particular a changed constructor argument at the same site. -/
namespace DerivedPair
open Combined Native Lean

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def changed := {projected with payload := projected.payload + 1}

theorem different : changed.payload ≠ projected.payload := by
  change projected.payload + 1 ≠ projected.payload
  omega

run_meta do
  let full ← ContractBridge.heads #[`CombinedMethods,`CombinedTotal,`OwnerBindings,`CombinedDeclare]
  let short ← ContractBridge.heads #[`CombinedMethods,`CombinedTotal,`OwnerBindings]
  let caller := (← getConstInfo ``Consumer.caller).type
  let hint ← ContractBridge.expose full caller
  let .thmInfo root ← getConstInfo ``Consumer.installed | throwError "missing installation"
  let args := root.value.getAppArgs
  unless root.value.isAppOfArity ``id 14 && args[0]! == hint &&
      args[1]!.isConstOf ``Consumer.caller && args[13]!.isConstOf ``Install.declareAB do
    throwError "expected the hinted caller applied directly to the constructor provider"
  let dispatch := (args.extract 5 14).map (·.getAppFn.constName?)
  let required := #[``Install.specAB,``Install.lifeAB,``Install.stableAB,``Eq.refl,``Eq.refl,
    ``Owner.Native.Installed.ops,``Install.active,``Install.destroyAB,``Install.declareAB]
  unless dispatch == required.map some do throwError "changed provider applications"
  logInfo m!"{(toJson (required.map Name.toString)).compress}"
  let noProvider ← ContractBridge.expose short caller
  unless noProvider == (← Meta.whnf caller) && noProvider != hint do
    throwError "found a predicate outside the provider set"
  let mutated := mkApp3 (mkConst ``Shape.contract) (mkConst ``changed)
    (mkConst ``Pair.clientAB) (mkConst ``ab)
  let result ← ContractBridge.expose full mutated
  unless result == (← Meta.whnf mutated) do throwError "bridged a changed payload"
  let ambiguous := full.push (``Shape.requireOwners,5)
  if (← observing? (ContractBridge.expose ambiguous caller)).isSome then
    throwError "accepted competing equivalent predicates"

#print axioms different
end DerivedPair
