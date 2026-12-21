import ReverseLink

/-! Inspect the selected providers at the application. Substitute one public
    proof at a time from the opposite order, keeping the original goal and
    the remaining arguments fixed. Check each substitute at its own type. -/
namespace ReversePair
open Lean Combined
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

run_meta do
  let env ← getEnv
  let .thmInfo t ← getConstInfo ``Client.installed | throwError "missing consumer installation"
  let args := t.value.getAppArgs
  let required := #[``Install.specBA,``Install.lifeBA,``Install.stableBA,``Install.zeroBA,``Eq.refl,
    ``Owner.Native.Installed.ops,``Install.active,``Install.destroyBA,``Install.declareBA]
  unless t.value.isAppOfArity ``Client.caller 12 &&
      (args.extract 3 12).map (·.getAppFn.constName?) == required.map some do
    throwError "unexpected installation {t.value}"
  unless args[8]!.appArg!.isConstOf ``Owner.Native.combinedBA do
    throwError "operation projection from wrong owner package"
  let accepted (term : Expr) := match Kernel.check env {} term with
    | .error _ => false
    | .ok ty => Kernel.isDefEqGuarded env {} ty t.type
  unless accepted t.value do throwError "original installation rejected"
  let oldOps ← Meta.mkProjection (mkConst ``Owner.Native.combinedAB) `ops
  let oldActive := mkApp (mkConst ``Install.active)
    (mkApp (mkConst ``Owner.Move.Ids.field) (mkConst ``Owner.Native.abIds))
  for (i,other) in [(3,mkConst ``Install.specAB),(4,mkConst ``Install.lifeAB),
      (5,mkConst ``Install.stableAB),(8,oldOps),(9,oldActive),
      (10,mkConst ``Install.destroyAB),(11,mkConst ``Install.declareAB)] do
    unless (Kernel.check env {} other).isOk do throwError "invalid control {i}"
    let changed := mkAppN t.value.getAppFn (args.set! i other)
    let .error (.appTypeMismatch _ _ app _ _) := Kernel.check env {} changed
      | throwError "expected an application type error for the other include order at {i}"
    unless app.isAppOfArity ``Client.caller (i+1) && app.appArg! == other do
      throwError "mismatch outside the changed argument {i}"
    logInfo m!"rejected AB replacement at {i}"

end ReversePair
