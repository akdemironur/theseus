import GuardPop
import InspectGuard

noncomputable section
namespace InspectGuard.Pop
open Theseus Library.IntList Framework Framework.Automatic Tests.Diagnostics.DiagnosticSite
open Logic Logic.Indexed Iris Iris.BI GuardPop
local bi (IProp CppGF)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def entry := cpp_select% (definition program "main")
def first := bind entry ``entry [5,0,1] 8 rfl rfl
def inner := bind entry ``entry [6,0,0,1] 8 rfl rfl
def outer := bind entry ``entry [6,0,1] 8 rfl rfl

/-- Keep the list, allocation and frame. Only the writable cell is gone. -/
theorem omitCell {V : View} {γ : GName} {s : Site} {xs : List Node}
    {j : Nat} {F : Assertion} {old : Int} :
    V.own γ s xs ∗ inventoryAt γ j F old ⊢ V.own γ s xs ∗ owner γ j .auto .int 1 ∗ F := by
  unfold inventoryAt Applications.Lists.output
  iintro ⟨S,⟨⟨A,-⟩,R⟩⟩
  iframe

attribute [local cpp_ledger] GuardPop.provider
attribute [local cpp_operation] Applications.Lists.declare Applications.Lists.scalar
  Applications.Lists.push Applications.Lists.empty GuardPop.consume Applications.Lists.early
  Applications.Lists.read

theorem client {V : View} (owners : Spec program V) : Complete program 39 := by
  cpp_inspect
    | cpp_replay_at [] =>
      cpp_automatic_start
      inspect_rights (⟨GuardPop.extract,GuardPop.restore⟩ : GuardPop.Route V)
    | cpp_probe_at [0] => apply selected outer
    | cpp_replay_at [0] =>
      apply selected first
      intro earlier atFirst
      rw [resolve first atFirst]
      run_tac mark
    | cpp_replay_at [1] =>
      apply selected inner
      intro middle atInner
      rw [resolve inner atInner]
      run_tac mark
    | cpp_replay_at [2] =>
      apply selected outer
      intro later atOuter
      rw [resolve outer atOuter]
      run_tac mark
    | cpp_probe_at [1,0] =>
      run_tac touchSkip
      apply Right.more
    | cpp_probe_at [1,0] => exact Right.short
    | cpp_replay_at [1,0] => apply Right.more
    | cpp_probe_at [1,0,0] => run_tac missingRule ``GuardPop.consume
    | cpp_replay_at [1,0,0] => cpp_automatic_run
    | cpp_probe_at [1,0,0,0] =>
      constructor
      run_tac Lean.Elab.Tactic.setGoals [(← Lean.Elab.Tactic.getMainGoal)]
    | cpp_replay_at [1,0,0,0] =>
      constructor <;> intro γ s xs j F x
    | cpp_probe_at [1,0,0,0,0] =>
      refine Take.before omitCell ?_
      cpp_reserve [@lendOutput,@lendCell]
    | cpp_probe_at [1,0,0,0,0] =>
      set_option theseus.spatialAttempts 0 in cpp_reserve [@lendOutput,@lendCell]
    | cpp_replay_at [1,0,0,0,1] => cpp_reserve
    | cpp_replay_at [1,0,0,0,0] => cpp_reserve [@lendOutput,@lendCell]
    | cpp_probe_at [2,0] => exact Right.short
    | cpp_replay_at [0,0] => cpp_apply_operation
  fail_if_success cpp_replay "guard.right" => exact Right.short
  cpp_replay "guard.right.goal2" => exact Right.short
  fail_if_success cpp_replay "guard.right.goal2" => exact Right.short
  cpp_replay "guard.right.goal1" => exact Right.short

#print axioms client
end InspectGuard.Pop
