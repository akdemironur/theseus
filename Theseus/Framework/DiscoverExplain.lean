import Theseus.Framework.Discover
import Theseus.Framework.DiscoverFailure

/-! Classify a selected failed implication from discovery. The countermodel
    is for the indicated abstract implication. It need not be reachable in
    the program. No diagnostic is an input to a provider proof. -/
namespace Theseus.Framework.Buffer.Discovery.Explain
open Linear Failure

/-- The search supplies the hypotheses and goal as ordinary data. The
    selected definition supplies all initializers, guards and updates. -/
structure Query where
  observed : Bool
  domain : List Form
  attempt : Unproved

def project (s : Space) (q : Query) : Option Trial := do
  match q.attempt with
  | .entry f => return entry s q.domain f
  | .step _ i branch pool f =>
    let edges ← s.edges.toOption
    let e ← edges[i]?
    guard (e.branch == branch)
    return Failure.step s q.domain pool e f
  | .exit i pool f =>
    let exit ← (s.regions s.plan.guard false)[i]?
    return Failure.finish s q.domain pool exit f

variable {p : Program}

def resolve (d : Definition p) (q : Query) : Option Trial := do
  let plan ← (Mutable.Flow.discover d.fn).toOption
  project { (Space.ofPlan plan).classify with observed := q.observed } q

def Refuted (d : Definition p) (q : Query) (v : List Int) : Prop :=
  ∃ t, resolve d q = some t ∧ Violates t v ∧ ¬ Valid t

theorem checked {d : Definition p} {q v}
    (h : (resolve d q).any (fun t => check t v) = true) : Refuted d q v := by
  simp only [Option.any_eq_true] at h
  obtain ⟨t,source,hit⟩ := h
  exact ⟨t, source, sound hit, refute (sound hit)⟩

open Lean Meta Elab Command

private def row (f : Form) : Lean.Expr :=
  mkApp2 (mkConst ``Form.mk) (toExpr f.coeffs) (toExpr f.bias)

private def rows (fs : List Form) : MetaM Lean.Expr :=
  mkListLit (mkConst ``Form) (fs.map row)

private def reify (q : Query) : MetaM Lean.Expr := do
  let a ← match q.attempt with
    | .entry f => pure (mkApp (mkConst ``Unproved.entry) (row f))
    | .step r i b hs f => pure (mkApp5 (mkConst ``Unproved.step) (toExpr r)
        (toExpr i) (toExpr b) (← rows hs) (row f))
    | .exit i hs f => pure (mkApp3 (mkConst ``Unproved.exit) (toExpr i) (← rows hs) (row f))
  return mkApp3 (mkConst ``Query.mk) (toExpr q.observed) (← rows q.domain) a

private def declare (id : Ident) (suffix : Name) (value : MetaM Lean.Expr) :
    CommandElabM Ident := do
  let n := (← getCurrNamespace) ++ id.getId ++ suffix
  liftTermElabM do
    let e ← value
    let ty ← inferType e
    addAndCompile (.defnDecl {
      name := n, levelParams := [], type := ty, value := e
      hints := .regular 1, safety := .safe })
    enableRealizationsForConst n
  return mkIdent n

private def phase : Unproved → String
  | .entry .. => "entry"
  | .step .. => "step"
  | .exit .. => "exit"

private def describe : Unproved → String
  | .entry f => s!"entry {repr f}"
  | .step r i b hs f => s!"step round {r} edge {i} path {b} with {hs.length} rows {repr f}"
  | .exit i hs f => s!"exit region {i} with {hs.length} rows {repr f}"

private def attempts (d : Ident) (phaseName : String) :
    CommandElabM (Name × Space × List Form × Array Unproved) := do
  unless ["entry", "step", "exit"].contains phaseName do
    throwError "expected entry, step or exit"
  let selected ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo d
  let ns := selected.getPrefix
  unless selected == ns ++ `selected do throwError "expected a discovery selection"
  liftTermElabM do
    let pre ← getConstInfo (ns ++ `allowed)
    let post ← getConstInfo (ns ++ `result)
    unless (← isDefEq pre.type (← Term.elabType (← `(List Int → Int → Prop)))) &&
        (← isDefEq post.type (mkConst ``Mutable.Post)) do
      throwError "expected mutable domain and postcondition"
  let p ← Mutable.Flow.analyzePlan "discovery" d
  let observed ← liftTermElabM do return (← cut? (ns ++ `result)).isSome
  let s := { (Space.ofPlan p).classify with observed }
  let query ← liftTermElabM do readQuery s (ns ++ `allowed) (ns ++ `result)
  let log ← match unprovedRows s query.domain query.result with
    | .ok log => pure log
    | .error errors => throwError "discovery stopped before ranking, {errors.back!}"
  let group := log.filter (phase · == phaseName)
  return (selected,s,query.domain,group)

/-- List a bounded window of unproved rows. No declarations are added. -/
elab "#cpp_discovery_rows " d:ident " on " kind:str " from " first:num
    " take " count:num : command => do
  unless count.getNat ≤ 32 do throwError "at most 32 rows at a time"
  let (name,_,_,group) ← attempts d kind.getString
  logInfo m!"{name} {group.size} unproved {kind.getString} implications"
  for i in [first.getNat:min group.size (first.getNat + count.getNat)] do
    logInfo m!"{i} {describe group[i]!}"

/-- Index unproved implications from zero in visit order within one
    phase. An inconclusive diagnosis produces no declaration. -/
elab "cpp_explain_discovery " id:ident " from " d:ident " on " kind:str
    idx:num " within " cap:num : command => do
  let phaseName := kind.getString
  let budget := cap.getNat
  if budget > 4096 then throwError "countermodel budget exceeds 4096"
  let (selected,s,domain,group) ← attempts d phaseName
  let some attempt := group[idx.getNat]?
    | throwError "no such {phaseName} implication among {group.size}"
  let q := Query.mk s.observed domain attempt
  let some t := project s q | throwError "missing discovery projection"
  let v ← match diagnose t budget with
    | .missingImage => throwError "unknown, missing affine image"
    | .badWidth => throwError "unknown, invalid coordinate width"
    | .exhausted => throwError "unknown, no violation within {budget} vectors"
    | .found v => pure v
  logInfo s!"{selected} index {idx.getNat} of {group.size} {describe attempt} abstract countermodel {v}"
  let req ← declare id `query (reify q)
  let vec ← declare id `vector (pure <| toExpr v)
  elabCommand (← `(theorem $id : Refuted $d $req $vec := checked (by decide)))

end Theseus.Framework.Buffer.Discovery.Explain
