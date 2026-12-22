import ReturnOpen
import MixOwnerControls

namespace Campaign
open Theseus Framework Framework.Automatic Library.Unique MixOwner

/-- In particular the observation cannot be read as a store-neutral local evaluation.
    The new index remains occupied by a retired slot, even for this getter. -/
theorem charged {m actual : Memory}
    (post : Library.Unique.Post m.enter actual 1 (fun _ => False) none) :
    actual ≠ m.enter ∧ actual.blocks.size = m.blocks.size + 1 ∧
      actual.blocks[m.blocks.size]? = some none := by
  have size : actual.blocks.size = m.blocks.size + 1 := post.size
  refine ⟨?_,size,post.retired m.blocks.size (Nat.le_refl _) (by omega)⟩
  intro eq
  have same : actual.blocks.size = m.blocks.size := congrArg (fun u => u.blocks.size) eq
  omega

theorem noUncharged {α : Type} {L : Ledger α} {xs : List α} {m : Memory} {n : Nat}
    {rest : List Scope} (seen : Frame L xs rest (n+1) m) : ¬ Frame L xs rest n m := by
  intro wrong
  have after := seen.size
  have before := wrong.size
  omega

theorem rejectRetained {α : Type} {L : Ledger α} {xs : List α} {rest : List Scope}
    {before after : Memory} {cost j : Nat}
    (exit : Remaining L xs rest before after cost) (owned : L.owns xs j) :
    ¬ ∃ block, after.blocks[j]? = some (some block) := by
  rintro ⟨block,retained⟩
  exact (exit.only j block retained).2 owned

#print axioms rejectRetained

attribute [-cpp_operation] Theseus.Applications.Owning.get Theseus.Applications.Owning.read
attribute [local cpp_operation] MixOwner.call MixOwner.guarded

open Lean Meta Elab Tactic in
elab "check_inner_residual" : tactic => do
  let saved ← saveState
  try
    evalTactic (← `(tactic| (
      cpp_automatic_start
      repeat' first | apply GateJoin.gate false | apply GateJoin.gate true | cpp_automatic_step)))
    let [a,b,c,g] ← getGoals | throwError "expected four residuals, got {(← getGoals).length}"
    for t in [a,b,c] do
      unless (← instantiateMVars (← t.getType)).isAppOf ``MixOwner.Demand do
        throwError "expected split"
    g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let_expr Automatic.Local _ _ p _ n e z := ty | throwError "expected Local, got {ty}"
      unless p.isConstOf ``program && (← isDefEq n (toExpr (14 : Nat))) &&
          (← isDefEq z (toExpr (42 : Int))) do throwError "wrong return site"
      let pos ← mkAppM ``Theseus.Info.atLoc #[← mkAppM ``Theseus.Expr.info #[e]]
      unless ← isDefEq pos (toExpr "case.cpp:7:56") do throwError "wrong site {pos}"
      setGoals [g]
      evalTactic (← `(tactic| fail_if_success exact MixOwner.checked))
  finally saved.restore
  logInfo "old route leaves three demands and Local at case.cpp:7:56 with 14 slots"

set_option maxHeartbeats 18000000 in
example {V : View} (owners : Spec program V) : Complete program 42 := by
  check_inner_residual
  exact caller owners

#print axioms charged
#print axioms noUncharged
end Campaign
