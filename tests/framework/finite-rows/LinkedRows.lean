import EntryAudit
import ClientRows
import ProviderRows

/-! Connect the isolated caller and provider inspections at the installed
    certificate. This audit reads the checked proof terms downstream of both
    workers. A proof of the right proposition alone does not identify its
    receiver. -/
namespace BitStack.LinkedRows
open Lean Meta Theseus.Framework.Finite Theseus.Logic

/-- Reduce annotations and head beta and let redexes only. In particular,
    do not unfold a projection or consult the value of a dead local. -/
private def peel : Nat → Expr → MetaM Expr
  | 0, _ => throwError "live table reduction budget exceeded"
  | n+1, e =>
    match e.getAppFn with
    | .mdata _ b => peel n (mkAppN b e.getAppArgs)
    | .letE _ _ v b _ => peel n (mkAppN (b.instantiate1 v) e.getAppArgs)
    | .lam .. => if e.isApp then peel n e.headBeta else pure e
    | _ => pure e

private def argsOf (term : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  let e ← peel 256 term
  unless e.isAppOfArity head arity do
    throwError "expected {head}/{arity}, saw {e.getAppFn.constName?}/{e.getAppNumArgs}"
  return e.getAppArgs

private def bodyOf (n : Name) (args : Array Expr) : MetaM Expr := do
  let .thmInfo ci ← getConstInfo n | throwError "missing theorem {n}"
  peel 256 (mkAppN ci.value args)

/-- Check proof identity by the live term. Definitional equality of proofs
    would accept every same-type replacement. -/
private def same (role : String) (actual expected : Expr) : MetaM Unit := do
  unless (← peel 256 actual).equal (← peel 256 expected) do
    throwError "changed live {role}"

/-- Check that the public table passes the installed provider through each
    direct-to-public conversion with the original action and state binders. -/
private def projections (expose : Array Expr) (provider : Expr) : MetaM Unit := do
  let fields ← argsOf (← bodyOf ``Provider.expose expose) ``Table.mk 9
  same "public judgment" fields[2]! (mkConst ``RefSpec)
  same "public model" fields[3]! (mkConst ``api)
  same "public program" fields[4]! (mkConst ``program)
  let sound ← argsOf fields[5]! ``Table.sound 6
  same "soundness receiver" sound[5]! provider
  for (i,field,n) in [(6,``Table.create,0),(7,``Table.release,2),(8,``Table.step,4)] do
    lambdaBoundedTelescope (← peel 256 fields[i]!) n fun xs proof => do
      unless xs.size == n do throwError "missing arguments for {field}"
      let publicArgs ← argsOf proof ``Direct.public 6
      same "conversion program" publicArgs[0]! (mkConst ``program)
      -- Direct abstracts the current memory, address and block implicitly.
      lambdaBoundedTelescope (← peel 256 publicArgs[5]!) 3 fun state body => do
        unless state.size == 3 do throwError "missing state arguments for {field}"
        let src ← argsOf body field (9+n)
        same "provider judgment" src[2]! (mkConst ``Direct)
        same "provider model" src[3]! (mkConst ``api)
        same "provider program" src[4]! (mkConst ``program)
        same "provider projection receiver" src[5]! provider
        for x in xs ++ state, j in [:n+3] do same "projection argument" src[6+j]! x

private def consumer (selected provider proof : Expr) : MetaM Unit := do
  let args ← argsOf proof ``caller 3
  same "caller program" args[0]! (mkConst ``program)
  let dispatch ← argsOf args[1]! ``ExactEntry.dispatch 4
  same "entry selection" dispatch[3]! selected
  let expose ← argsOf args[2]! ``Provider.expose 5
  same "public table receiver" expose[4]! provider
  projections expose provider

private def sequences (proof provider : Expr) : MetaM Unit := do
  lambdaBoundedTelescope (← peel 256 proof) 5 fun xs body => do
    let #[word,legal,ghost,mem,id] := xs | throwError "missing sequence binders"
    let owned ← argsOf body ``Provider.owned 10
    same "slot identifier" owned[3]! id
    same "sequence receiver" owned[5]! provider
    for x in #[word,legal,ghost,mem], i in [:4] do
      same "sequence argument" owned[6+i]! x

private def safety (proof normal : Expr) : MetaM Unit := do
  let args ← argsOf normal ``VerifiedMain.normal 3
  same "normal result receiver" args[2]! proof

/-- Only credit a rejection if the altered term is still well typed with
    the same result and the expected receiver check is what failed. -/
private def reject (original changed : Expr) (role : String)
    (inspect : Expr → MetaM Unit) : MetaM Unit := do
  let env ← getEnv
  let .ok ty ← pure (Kernel.check env {} original) | throwError "invalid installed {role}"
  let .ok ty' ← pure (Kernel.check env {} changed) | throwError "ill-typed {role} control"
  unless Kernel.isDefEqGuarded env {} ty ty' do throwError "type changed for {role}"
  try
    inspect changed
  catch ex =>
    if (← ex.toMessageData.toString) == "changed live " ++ role then return
    throw ex
  throwError "accepted proxy for {role}"

/-- The proxies project proofs of exactly the right types from the
    installed certificate. A genuine provider in an unused let must not
    satisfy the inspection. -/
private def controls (selected provider proof seqs normal : Expr) : MetaM Unit := do
  let proxy ← mkAppM ``Certified.operations #[mkConst ``linked]
  let ty ← inferType provider
  let exposed ← peel 256 proof.appArg!
  for replacement in [proxy, mkLet `unused ty provider proxy] do
    let altered := mkApp proof.appFn! (mkApp exposed.appFn! replacement)
    reject proof altered "public table receiver" (consumer selected provider)
  let changed ← lambdaBoundedTelescope (← peel 256 seqs) 5 fun xs body => do
    let app ← peel 256 body
    mkLambdaFVars xs (mkAppN app.getAppFn (app.getAppArgs.set! 5 proxy))
  reject seqs changed "sequence receiver" (sequences · provider)
  let other ← mkAppM ``Certified.main #[mkConst ``linked]
  let changed := mkApp (← peel 256 normal).appFn! other
  reject normal changed "normal result receiver" (safety proof)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
run_meta do
  let atRoot ← argsOf (← bodyOf ``linked #[]) ``Certified.project 12
  same "entry statement" atRoot[6]! (mkConst ``entryBody)
  discard <| argsOf atRoot[9]! ``ExactEntry.mk 6
  same "provider theorem" atRoot[10]! (mkConst ``operations)
  same "client theorem" atRoot[11]! (mkConst ``caller)
  let install ← argsOf (← bodyOf ``Certified.project atRoot) ``Certified.link 10
  let cert ← argsOf (← bodyOf ``Certified.link install) ``Certified.mk 12
  same "coverage" cert[6]! atRoot[7]!
  same "header link" cert[7]! atRoot[8]!
  let provider ← peel 256 cert[8]!
  let supplied ← argsOf provider ``operations 2
  same "linked program" supplied[0]! (mkConst ``program)
  same "provider link" supplied[1]! cert[7]!
  let proof ← peel 256 cert[10]!
  consumer atRoot[9]! provider proof
  sequences cert[9]! provider
  safety proof cert[11]!
  logInfo "BitStack.linked checked the live caller, provider, projections, sequences and safety"
  controls atRoot[9]! provider proof cert[9]! cert[11]!
  logInfo "rejected two table proxies, a sequence proxy and a normal-result proxy"

end BitStack.LinkedRows
