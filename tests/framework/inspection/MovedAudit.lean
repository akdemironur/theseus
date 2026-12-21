import MovedReplay
import tests.framework.KernelDeps

namespace Theseus.Tests.MovedRead
open Framework Logic Diagnostics Lean

/-- Keep the entire parent telescope while selecting the right conjunct. -/
private def rightType : Lean.Expr → CoreM Lean.Expr
  | .forallE n t b bi => return .forallE n t (← rightType b) bi
  | t => do
    unless t.isAppOfArity ``And 2 do throwError "expected two required children"
    return t.appArg!

private def uses (key : Name) : Lean.Expr → Nat
  | .const n _ => if n == key then 1 else 0
  | .app f a => uses key f + uses key a
  | .lam _ _ b _ | .proj _ _ b | .mdata _ b => uses key b
  | .letE _ _ v b _ => uses key v + uses key b
  | _ => 0

set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let .thmInfo parent ← getConstInfo ``pair | throwError "expected parent proof"
  unless (← rightType parent.type) == (← getConstInfo ``one).type do
    throwError "standalone replay changed the target or telescope"
  for (key,n) in [(``selectSite,2),(``resolve,2),(``priorRule,1),(``movedRule,1)] do
    unless uses key parent.value == n do throwError "unexpected use count for {key}"
  let blocked := [``dropTicket,`Theseus.Tests.Diagnostics.MovedSite,`Theseus.Tests.Diagnostics.AwardSite]
  let required := [``selectSite,``resolve,``Occurrence.At.unique,``DiagnosticSite.bind,
    ``movedAt,``movedRule,``MovedRead.read,``Source.Reads.mul,``Eval.binary,
    ``Indexed.agreement,``Indexed.Rule.lift,``Take.rule,``Take.last]
  checkPass env [``one] (blocked ++ [``pair,``priorRule,``priorAt]) required
  checkPass env [``pair] (``one :: blocked) (required ++ [``priorAt,``priorRule])
  checkPass env [``rejectExchange] blocked [``identities,``priorAt,``movedAt,``Occurrence.At.unique]

end Theseus.Tests.MovedRead
