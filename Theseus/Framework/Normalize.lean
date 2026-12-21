import Lean
import Theseus.Logic.Slice
import Theseus.Library.Padding

/-!
Opt-in typed hash-consing for completed local proofs. Exact expression
and inferred type equality are necessary for each reuse. A table belongs
to one pass through one lexical scope. No table is exported, attached
to a goal, or retained in restored tactic state. Proof production and
measurement both refuse unresolved metavariables. The final term is
checked for syntactic identity and against the current goal.
-/
namespace Theseus.Framework.Normalize
open Lean Meta Elab Tactic
private abbrev E := Lean.Expr

structure Counts where
  visited : Nat := 0
  depth : Nat := 0
  binders : Nat := 0
  scopes : Nat := 1
  eligible : Nat := 0
  distinct : Nat := 0
  hits : Nat := 0
  reused : Nat := 0
  mismatches : Nat := 0
  deriving Inhabited, Repr, ToJson

private structure Arena where
  counts : Counts := {}
  cache : Std.HashMap UInt64 (List (E × E)) := {}
  share : Bool
  forceCollision : Bool
  deriving Inhabited

private def head (e : E) : Bool :=
  e.isApp && [``List.length,``List.set,``Array.size,``Logic.Indexed.advance,``Addr.block,
    ``Addr.index,``Nat.add,``Nat.mul,``HAdd.hAdd,``HMul.hMul,``Int.ofNat,``Fin.val].any e.isAppOf

private def eligible (ty : E) : Bool :=
  ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isConstOf ``Addr ||
    (ty.isAppOfArity ``List 1 && ty.appArg!.isConstOf ``Int)

private def intern (s : Arena) (e : E) : MetaM (E × Arena) := do
  unless head e do return (e,s)
  let ty ← instantiateMVars (← inferType e)
  unless eligible ty do return (e,s)
  if ty.hasMVar || e.hasMVar || ty.hasLooseBVars || e.hasLooseBVars then
    throwError "unresolved normalization key"
  let digest := if s.forceCollision then 0 else mixHash (hash e) (hash ty)
  let old := s.cache.getD digest []
  let mut c := {s.counts with eligible := s.counts.eligible + 1}
  for (saved,kind) in old do
    if e.equal saved && ty.equal kind then
      let counts := {c with hits := c.hits + 1, reused := c.reused + s.share.toNat}
      return (if s.share then saved else e,{s with counts})
    c := {c with mismatches := c.mismatches + 1}
  let counts := {c with distinct := c.distinct + 1}
  return (e,{s with counts, cache := s.cache.insert digest ((e,ty) :: old)})

private def child (s : Arena) : Arena :=
  {s with cache := {}, counts := {s.counts with scopes := s.counts.scopes + 1}}

private def depthLimit : Nat := 2048

/-- Open each binder with a fresh local. Abstract only the variable
created by that opening. An inner arena returns counts, never entries.
Siblings share a visit count and get the same remaining path length. -/
private def visit (s : Arena) (e : E) (fuel b : Nat) : MetaM (E × Arena) := do
  let .succ rest := fuel | throwError "normalization budget exceeded"
  if s.counts.visited ≥ 250000 then throwError "normalization budget exceeded"
  let d := depthLimit - rest
  let stats := {s.counts with visited := s.counts.visited + 1}
  let s := {s with counts := {stats with depth := max d stats.depth, binders := max b stats.binders}}
  match e with
  | .app f a =>
    let (fn,s) ← visit s f rest b
    let (arg,s) ← visit s a rest b
    intern s (.app fn arg)
  | .proj t i a =>
    let (arg,s) ← visit s a rest b
    return (.proj t i arg,s)
  | .mdata data a =>
    let (arg,s) ← visit s a rest b
    return (.mdata data arg,s)
  | .lam n ty body bi | .forallE n ty body bi =>
    let (domain,s) ← visit s ty rest b
    withLocalDecl n bi domain fun x => do
      let (inner,sub) ← visit (child s) (body.instantiate1 x) rest (b+1)
      let closed := inner.abstract #[x]
      let result := if e.isLambda then Lean.Expr.lam n domain closed bi
        else Lean.Expr.forallE n domain closed bi
      return (result,{s with counts := sub.counts})
  | .letE n ty val body nondep =>
    let (domain,s) ← visit s ty rest b
    let (value,s) ← visit s val rest b
    withLetDecl n domain value (nondep := nondep) fun x => do
      let (inner,sub) ← visit (child s) (body.instantiate1 x) rest (b+1)
      return (.letE n domain value (inner.abstract #[x]) nondep,{s with counts := sub.counts})
  | .mvar _ | .bvar _ => throwError "open term in normalization"
  | _ => return (e,s)
termination_by structural fuel

/-- Independent validation also covers a corrupted reconstruction with
the right type but a different index or conversion. -/
def validate (original output : Lean.Expr) : MetaM Unit := do
  if original.hasMVar || output.hasMVar || original.hasLooseBVars || output.hasLooseBVars then
    throwError "unresolved normalization check"
  unless original.equal output do throwError "normalization changed expression"
  check output
  unless (← inferType output).equal (← inferType original) do
    throwError "normalization changed type"

/-- The collision flag exercises bucket validation, never a proof mode. -/
def prepare (input : Lean.Expr) (share := true) (forceCollision := false) :
    MetaM (Lean.Expr × Counts) := do
  let original ← instantiateMVars input
  if original.hasMVar || original.hasLooseBVars then throwError "unresolved normalization term"
  check original
  let (output,s) ← visit {share,forceCollision} original depthLimit 0
  validate original output
  return (if share then output else original,s.counts)

private def wrap (action : Syntax) (share : Bool) : TacticM Unit := withMainContext do
  let saved ← Tactic.saveState
  try
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    if target.hasMVar then throwError "unresolved target"
    let pending ← mkFreshExprSyntheticOpaqueMVar target
    let remain ← withoutRecover (evalTacticAt action pending.mvarId!)
    unless remain.isEmpty do throwError "normalization requires a complete local proof"
    let (result,counts) ← prepare pending share
    unless ← isDefEq target (← inferType result) do throwError "different normalization goal"
    g.assign result
    replaceMainGoal []
    logInfo m!"normalize {← Term.getDeclName?} sharing={share} {(toJson counts).compress}"
  catch ex =>
    saved.restore true
    throw ex

elab "cpp_share_terms" " => " action:tacticSeq : tactic => wrap action true
elab "cpp_count_terms" " => " action:tacticSeq : tactic => wrap action false

end Theseus.Framework.Normalize
