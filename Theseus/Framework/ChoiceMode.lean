import Theseus.Framework.ChoiceTrace
import Lean.Elab.Term
import Lean.Elab.ConfigEval.Instances
import Lean.Meta.Reduce

/-! Instrument closed policy resolution during elaboration. Only the
literal ordinals survive in the term. A consumer still needs the
kernel proof of acceptance against the typed inputs. -/
namespace Theseus.Framework.Revalidate.ChoiceTrace
open Lean Meta Elab Term

structure Selection where
  ordinals : List Nat
  attempts : List Name

def closed (stx : Syntax) (ty : Name) : TermElabM Lean.Expr := do
  let value ← instantiateMVars (← elabTermAndSynthesize stx (some (mkConst ty)))
  if value.hasMVar || value.hasFVar || value.hasLooseBVars then
    throwErrorAt stx "expected a closed policy or plan"
  return value

def select (cfg plan : Lean.Expr) : MetaM Selection := withTransparency .all do
  let value ← reduce (mkApp2 (mkConst ``collect) cfg plan)
  unless value.isAppOfArity ``Report.mk 2 do throwError "nonliteral choice trace"
  let steps ← ConfigEval.EvalExpr.evalListExpr ConfigEval.EvalExpr.evalNatExpr value.appFn!.appArg!
  let names ← ConfigEval.EvalExpr.evalListExpr ConfigEval.EvalExpr.evalNameExpr value.appArg!
  return ⟨steps,names⟩

def render (p : Lean.Expr) (s : Selection) : TermElabM Lean.Expr := do
  logInfo (Json.mkObj [("schema",toJson "theseus.choices/1"),
    ("attempts",toJson (s.attempts.map Name.toString)),("ordinals",toJson s.ordinals)]).compress
  let expected ← withTransparency .all do
    ConfigEval.EvalExpr.evalNatExpr (← reduce (mkApp (mkConst ``searches) p))
  unless s.ordinals.length == expected do
    throwError "incomplete policy resolution"
  return toExpr s.ordinals

elab "cpp_choices% " cfg:term:arg p:term:arg : term => do
  let c ← closed cfg ``Policy
  let q ← closed p ``Plan
  render q (← select c q)

end Theseus.Framework.Revalidate.ChoiceTrace
