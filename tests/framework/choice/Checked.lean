import CommandCost
open Lean Elab
namespace Checked
private def stage (name : Name) (proof : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name, type := mkConst ``True, value := proof, levelParams := []})
  return mkConst name

elab "chain_checks" : term => do
  let mut proof := mkConst ``True.intro
  let snap ← saveState
  try
    CommandCost.search do
      CommandCost.search do
        discard <| getConstInfo `Missing.Name
  catch _ => snap.restore
  for i in [1:6] do
    let name := Name.str `Checked.chain ("_proof_" ++ toString i)
    proof ← CommandCost.validation (stage name proof)
  return proof

elab "dropped_check" : term => do
  let save ← getTraceState
  let pr ← stage `Checked.missing (mkConst ``True.intro)
  setTraceState save
  return pr

elab "nested_check" : term => do
  CommandCost.search <| stage `Checked.intersecting (mkConst ``True.intro)

cost_theorem chain : True := chain_checks
cost_theorem lost : True := dropped_check
cost_theorem overlap : True := nested_check
#print axioms chain
#print axioms lost
#print axioms overlap
end Checked
