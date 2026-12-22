import Theseus.Framework.SpecCheck
import Lean.Util.CollectAxioms

/-! Opt in from an ordinary Lean proof file.

`cpp_check_spec name on source against contract checks (.witness x y) := proof`
emits a normal checked theorem and a single JSON record. The command reads
the source location from the selected imported statement. Supplying
`reports .unknownEquivalence` instead of a test records only a diagnostic.
The two forms have disjoint types. See tests/framework/specification for
source preparation, automatic arithmetic and execution replay. -/

namespace Theseus.Framework.SpecCheck
open Lean Meta Elab Command

private def location (src : Lean.Expr) : MetaM (String × String) := withTransparency .all do
  let some site := getStringValue? (← whnf (← mkAppM ``Source.site #[src]))
    | throwError "source location is unresolved"
  if site.isEmpty then throwError "selected statement has no source location"
  let selected ← mkAppM ``Source.selected #[src]
  let fn ← mkAppM ``Definition.fn #[selected]
  let some key := getStringValue? (← whnf (← mkAppM ``Func.name #[fn]))
    | throwError "source definition is unresolved"
  return (key,site)

/-- A name in the right namespace can still be an opaque user definition.
    Accept only the actual nullary constructors for this channel. -/
private def report (src contract value : Lean.Expr) (evidence : Option Name)
    (q : String) : MetaM String := do
  let kind := if evidence.isSome then ``Status else ``Notice
  let .const tag _ := (← whnf value).consumeMData
    | throwError "expected a constructor of {kind.getString!}"
  unless (← getConstInfoInduct kind).ctors.contains tag do
    throwError "expected a constructor of {kind.getString!}"
  let (key,site) ← location src
  let status := tag.getString!
  return Json.compress (Json.mkObj [
    ("source", toJson (← ppExpr src).pretty), ("key",toJson key), ("site",toJson site),
    ("contract", toJson (← ppExpr contract).pretty), ("status",toJson status),
    ("query",toJson q), ("checked",toJson evidence.isSome),
    ("theorem",toJson (evidence.map Name.toString))])

private def closed (n : Name) : MetaM String := do
  let info ← getConstInfo n
  let_expr Checks _ _ s c q := info.type.consumeMData
    | throwError "expected a closed specification query"
  for ax in ← collectAxioms n do
    unless [``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "specification evidence {n} uses forbidden axiom {ax}"
  report s c (← mkAppM ``Test.status #[q]) (some n) (← ppExpr q).pretty

elab "cpp_check_spec " n:ident " on " s:term:arg " against " c:term:arg
    " checks " q:term:arg " := " proof:term : command => do
  elabCommand (← `(command| theorem $n : Checks $s $c $q := $proof))
  let key := (← getCurrNamespace) ++ n.getId
  let result ← liftTermElabM <| closed key
  logInfoAt n result

elab "cpp_check_spec " "on " s:term:arg " against " c:term:arg
    " reports " note:term:arg : command => do
  let result ← liftTermElabM do
    let check ← Term.elabTermAndSynthesize (← `(Checks $s $c Test.inconsistent)) none
    let_expr Checks _ _ src contract _ := check.consumeMData
      | throwError "expected a source and matching contract"
    let value ← Term.elabTermAndSynthesize note (some (mkConst ``Notice))
    report src contract value none "diagnostic"
  logInfoAt note result

/-- Reduce just the listed contract and observation definitions. Execution
    evidence, when needed, can be listed alongside them. The universal
    arithmetic goals use ordinary omega. Other obligations remain visible. -/
macro "cpp_spec" " [" defs:term,* "]" : tactic =>
  `(tactic| (simp only [Checks,Contract.Allows,Contract.Legal,$[$defs:term],*]
             all_goals first | decide +kernel | omega | skip))

end Theseus.Framework.SpecCheck
