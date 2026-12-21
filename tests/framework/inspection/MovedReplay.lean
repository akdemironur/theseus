import MovedRead
import Theseus.Framework.Inspect
import Theseus.Framework.SpatialPlan

noncomputable section
namespace Theseus.Tests.MovedRead
open Framework Logic Logic.Indexed Library.Tutorial Diagnostics Diagnostics.DiagnosticSite
open Iris Iris.BI
local bi (IProp CppGF)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem rejectExchange :
    ¬ Nonempty (Bound original ``original [1,0] 0 moved) ∧
    ¬ Nonempty (Bound relocated ``relocated [1,0] 0 prior) := by
  have ne := identities.2.2.2.2.2.2
  constructor
  · rintro ⟨wrong⟩
    exact ne (resolve priorAt wrong.certificate).symm
  · rintro ⟨wrong⟩
    exact ne (resolve movedAt wrong.certificate)

variable {γ : GName} {m : Memory} {a : Addr} {g : Nat} {x : Int} {F : Assertion}

/-- Discard just the live ticket while keeping the caller frame. -/
theorem dropTicket : F ∗ integer γ a g x ⊢ F := by
  iintro ⟨H,-⟩
  iexact H

open Lean Meta Elab Tactic in
private def mark : TacticM Unit := withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOfArity ``Expression 6 do throwError "expected an indexed expression"
  let tag ← VC.span ty.getAppArgs[2]! {route := "award.return", kind := "expression"}
  if tag.first.isEmpty then throwError "missing source location"
  (← getMainGoal).setTag (tag.tag "operand")

open Lean Meta Elab Tactic in
private def unregister (rule : Name) : TacticM Unit := withoutModifyingEnv do
  let some ext := (← labelExtensionMapRef.get)[`cpp_vc_rule]? | throwError "missing label"
  unless (← labelled `cpp_vc_rule).contains rule do throwError "absent registration"
  modifyEnv fun env => ext.modifyState env fun labels => labels.erase rule
  evalTactic (← `(tactic| cpp_apply_vc))

-- The old rule is visible and the ticket is in hand.
attribute [local cpp_vc_rule] priorRule
#cpp_probe_vc moved : ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (x : Int) (F : Assertion),
  m.lookup "d0" = .ok (.loc a) → Fits (x*2) →
  Take iprop(F ∗ integer γ a g x) (integer γ a g x) F →
  Expression γ shifted moved m iprop(F ∗ integer γ a g x) (observed γ m a g x (x*2) F)

-- The correct rule is now visible, but only the frame is available.
attribute [local cpp_vc_rule] movedRule
#cpp_probe_vc moved : ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (x : Int) (F : Assertion),
  m.lookup "d0" = .ok (.loc a) → Fits (x*2) →
  Expression γ shifted moved m F (observed γ m a g x (x*2) F)

#cpp_probe_vc moved : ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (x : Int) (F : Assertion),
  m.lookup "d0" = .ok (.loc a) → Fits (x*2) →
  Take iprop(F ∗ integer γ a g x) (integer γ a g x) F →
  Expression γ shifted moved m iprop(F ∗ integer γ a g x) (observed γ m a g x (x*2) F)

/-- Independently recheck just the moved expression, with the same caller telescope. -/
theorem one (lookup : m.lookup "d0" = .ok (.loc a)) (safe : Fits (x*2)) :
    Expression γ shifted moved m iprop(F ∗ integer γ a g x) (observed γ m a g x (x*2) F) := by
  apply selectSite movedAt
  intro operand atMoved
  rw [resolve movedAt atMoved]
  have own : Take iprop(F ∗ integer γ a g x) (integer γ a g x) F := by cpp_reserve
  cpp_apply_vc

/-- Keep both sites under a single parent. The moved expression is discharged first.
    The standalone proof has no registration. -/
theorem pair (lookup : m.lookup "d0" = .ok (.loc a)) (safe : Fits (x*2)) :
    Expression γ library prior m iprop(F ∗ integer γ a g x) (observed γ m a g x (x*2) F) ∧
    Expression γ shifted moved m iprop(F ∗ integer γ a g x) (observed γ m a g x (x*2) F) := by
  cpp_inspect
    | cpp_replay_at [] =>
      constructor <;> run_tac mark
    | cpp_probe_at [1] => apply selectSite priorAt
    | cpp_probe_at [0] => apply selectSite movedAt
    | cpp_replay_at [0] =>
      apply selectSite priorAt
      intro operand atPrior
      rw [resolve priorAt atPrior]
      run_tac mark
    | cpp_replay_at [1] =>
      apply selectSite movedAt
      intro operand atMoved
      rw [resolve movedAt atMoved]
      run_tac mark
    | cpp_probe_at [0,0] => apply movedRule
    | cpp_probe_at [1,0] =>
      have own : Take iprop(F ∗ integer γ a g x) (integer γ a g x) F := by cpp_reserve
      run_tac unregister ``movedRule
    | cpp_probe_at [1,0] => cpp_apply_vc
    | cpp_replay_at [1,0] =>
      suffices own : Take iprop(F ∗ integer γ a g x) (integer γ a g x) F by cpp_apply_vc
    | cpp_probe_at [1,0,0] =>
      refine Take.before dropTicket ?_
      cpp_reserve
    | cpp_replay_at [1,0,0] => cpp_reserve
  cpp_replay "award.return" => exact priorRule lookup safe (.last _ (.self _))

#print axioms rejectExchange
#print axioms dropTicket
#print axioms one
#print axioms pair
end Theseus.Tests.MovedRead
