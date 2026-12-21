import GuardMove
import InspectGuard

noncomputable section
namespace InspectGuard.Move
open Theseus Library.Unique Framework Framework.Automatic Tests.Diagnostics.DiagnosticSite
open Logic Logic.Indexed Iris Iris.BI Campaign
local bi (IProp CppGF)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def entry := cpp_select% (definition program "main")
def first := bind entry ``entry [2,0,1] 8 rfl rfl
def second := bind entry ``entry [3,0,1] 8 rfl rfl

/-- Deliberately discard the receiver's ownership before attempting get. -/
theorem omitReceiver {V : View} {γ : GName} {s : Site} {h : Holding} {zs : List Item} :
    V.own γ s h ∗ V.items γ zs ⊢ V.items γ zs := by
  iintro ⟨-,F⟩
  iexact F

attribute [local cpp_ledger] GuardMove.provider
attribute [local cpp_operation] Applications.Owning.fresh Applications.Owning.move GuardMove.observeGet

theorem client {V : View} (owners : Spec program V) : Complete program 27 := by
  cpp_inspect
    | cpp_replay_at [] =>
      cpp_automatic_start
      inspect_rights (⟨GuardMove.extract,GuardMove.restore⟩ : GuardMove.Route V)
    | cpp_probe_at [0] => apply selected second
    | cpp_replay_at [0] =>
      apply selected first
      intro lhs atFirst
      rw [resolve first atFirst]
      run_tac mark
    | cpp_replay_at [1] =>
      apply selected second
      intro rhs atSecond
      rw [resolve second atSecond]
      run_tac mark
    | cpp_probe_at [1,0] =>
      run_tac touchSkip
      apply Right.more
    | cpp_probe_at [1,0] => exact Right.short
    | cpp_replay_at [1,0] => apply Right.more
    | cpp_probe_at [1,0,0] => run_tac missingRule ``GuardMove.observeGet
    | cpp_replay_at [1,0,0] => cpp_automatic_run
    | cpp_probe_at [1,0,0,0] =>
      constructor
      run_tac Lean.Elab.Tactic.setGoals [(← Lean.Elab.Tactic.getMainGoal)]
    | cpp_replay_at [1,0,0,0] =>
      constructor <;> intro γ s h zs
    | cpp_probe_at [1,0,0,0,0] =>
      refine Take.before omitReceiver ?_
      cpp_reserve [@GuardMove.lend]
    | cpp_replay_at [1,0,0,0,1] => cpp_reserve
    | cpp_replay_at [1,0,0,0,0] => cpp_reserve [@GuardMove.lend]
    | cpp_probe_at [0,0] => exact Right.short
    | cpp_replay_at [0,0] => cpp_apply_operation
  cpp_replay "guard.right" => exact Right.short

#print axioms client
end InspectGuard.Move
