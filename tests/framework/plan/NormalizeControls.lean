import Theseus.Framework.Normalize
import Theseus.Framework.Integral

namespace Theseus.Tests.Normalization
open Lean Meta Framework.Normalize

theorem bound (i j : Nat) : (i+j, i+j) = (i+j,i+j) := by
  cpp_share_terms => rfl

run_meta do
  let nat := mkConst ``Nat
  let pair ← mkAppM ``Prod.mk #[mkNatLit 1,mkNatLit 1]
  let arg := mkBVar 0
  let first := mkNatAdd arg (mkNatLit 1)
  let second := mkNatAdd arg (mkNatLit 2)
  let lam (t : Lean.Expr) := mkLambda `x .default nat t
  let twins ← mkAppM ``Prod.mk #[lam first,lam first]
  let (out,c) ← prepare twins
  unless out.equal twins && c.hits = 0 && c.distinct = 2 && c.scopes ≥ 3 do
    throwError "cache survived binder re-entry"
  let both := lam (mkApp4 pair.getAppFn nat nat first second)
  let (out,c) ← prepare both true true
  unless out.equal both && c.hits = 0 && c.mismatches > 0 do
    throwError "collision confused two indices"
  let same := lam (mkApp4 pair.getAppFn nat nat first first)
  let (out,c) ← prepare same
  unless out.equal same && c.hits = 1 && c.reused = 1 do
    throwError "equal occurrences in one scope were not shared"
  let hole ← mkFreshExprMVar nat
  let raw := mkNatAdd hole (mkNatLit 1)
  let saved ← saveState
  let refused ← try
    let _ ← prepare raw
    pure false
  catch ex =>
    unless (← ex.toMessageData.toString).contains "unresolved normalization" do throw ex
    pure true
  unless refused do throwError "unassigned metavariable was cached"
  hole.mvarId!.assign (mkNatLit 3)
  let (a,left) ← prepare raw
  saved.restore
  hole.mvarId!.assign (mkNatLit 4)
  let (b,right) ← prepare raw
  unless !a.equal b && left.hits = 0 && right.hits = 0 do
    throwError "normalization survived metavariable reassignment"
  saved.restore
  hole.mvarId!.assign (mkNatLit 3)
  let (again,retry) ← prepare raw
  unless a.equal again && retry.hits = 0 do
    throwError "restored equal expression reused stale entry"

-- Leftover children invalidate the entire attempt, including its temporary
-- assignment. Siblings must remain available for a fresh independent pass.
theorem recoverAfterChildren : True ∧ True := by
  fail_if_success cpp_share_terms => constructor
  constructor
  · cpp_share_terms => exact True.intro
  · exact True.intro

run_meta do
  let reject (a b : Lean.Expr) : MetaM Unit := do
    check a
    check b
    unless ← isDefEq (← inferType a) (← inferType b) do
      throwError "control must have identical types"
    let refused ← try
      validate a b
      pure false
    catch ex =>
      unless (← ex.toMessageData.toString).contains "normalization changed expression" do throw ex
      pure true
    unless refused do throwError "accepted corrupted term"
  let signed := mkConst ``Framework.Integral.Width.i32
  let unsigned := mkConst ``Framework.Integral.Width.u32
  let image := mkConst ``Framework.Integral.Width.image
  let value := mkApp (mkConst ``Int.negSucc) (mkNatLit 0)
  reject (mkApp2 image signed value) (mkApp2 image unsigned value)
  let p := mkApp2 (mkConst ``Addr.mk) (mkNatLit 2) (mkNatLit 0)
  let shift := mkApp (mkConst ``Logic.Indexed.advance) p
  reject (mkApp shift (mkNatLit 3)) (mkApp shift (mkNatLit 4))

end Theseus.Tests.Normalization
