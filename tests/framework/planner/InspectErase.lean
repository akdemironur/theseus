import Theseus.Framework.Inspect
import Theseus.Framework.InvokePlan
import Program

/-! A single inspection follows the selected function through the real loop,
including the source store and its five preservation conditions. -/
namespace Theseus.Tests.InspectErase
open Framework Framework.Buffer Framework.Invoke Erase
open Lean Elab Tactic

def selected := cpp_select% (definition program "_Z9clear_allPii")
def sweep := cpp_select% (selected.position 0)
def other := cpp_select% ((cpp_select% (definition program "_Z9clear_oneRi")).position 0)

/-- Perturb only the presentation route on two genuine children. Keep each
child's phase, rule, source positions, resources and target intact. -/
private def equalLabels : TacticM Unit := do
  let [init,_,cost,_,_,_,_] ← getGoals | throwError "expected all seven loop premises"
  for g in [init,cost] do
    let c := VC.context (← g.getTag)
    g.setTag ({c with route := "loop.check"}.tag "check")

/-- A rejected attempt at proving the sibling cost from the initiation trial. -/
private def touchCost : TacticM Unit := do
  let goal ← getMainGoal
  for (g,d) in (← getMCtx).decls do
    let c := VC.context d.userName
    if g != goal && c.route == "loop.check" && c.kind == "cost" then
      g.assign (← Meta.mkEqRefl (mkNatLit 2))
      return
  throwError "missing cost sibling"

set_option maxHeartbeats 4500000 in
theorem clearAll : Contract program selected.key (fun xs => xs.length ≤ 2147483647)
    (fun _ => 2) (fun xs => List.replicate xs.length 0) := by
  fail_if_success
    cpp_inspect
      | cpp_replay_at [] => cpp_range_enter selected
      | cpp_replay_at [] => cpp_range_enter selected
  cpp_inspect
    | cpp_probe_at [] => cpp_vc_store
    | cpp_replay_at [] => cpp_range_enter selected
    | cpp_replay_at [0] =>
      intro c xs length ok room
      cpp_vc_run
    | cpp_probe_at [0,0] => cpp_vc_loop other using ((suffix 0).loop xs) xs.length
    | cpp_probe_at [0,0] =>
      cpp_vc_loop sweep using ((suffix 0).loop xs) xs.length
      run_tac setGoals [(← getMainGoal)]
    | cpp_replay_at [0,0] =>
      cpp_vc_loop sweep using ((suffix 0).loop xs) xs.length
      run_tac equalLabels
    | cpp_probe_at [0,0,0] =>
      run_tac touchCost
      exact Nat.le_refl _
    | cpp_probe_at [0,0,0] => exact Eq.refl 2
    | cpp_probe_at [0,0,2] => exact Eq.refl 2
    | cpp_replay_at [0,0,2] => exact Eq.refl 2
    | cpp_replay_at [0,0,0] => exact Nat.le_refl _
    | cpp_replay_at [0,0,1] => rfl
    | cpp_replay_at [0,0,3] => exact ((suffix 0).start xs).symm
    | cpp_replay_at [0,0,4] =>
      intro k bound
      simp only [Countdown.loop] at *
      cpp_vc_run
    | cpp_replay_at [0,0,5] =>
      rintro (_|k) bound active
      · exact absurd active (Nat.lt_irrefl _)
      simp only [Countdown.loop] at *
      cpp_vc_run
    | cpp_probe_at [0,0,5,0] => assumption
    | cpp_replay_at [0,0,5,0] => rw [Countdown.width]; omega
    | cpp_replay_at [0,0,5,1] => cpp_vc_next k
    | cpp_replay_at [0,0,5,1,4] => exact (suffix 0).step xs k bound
  cpp_vc_auto
  intro k _ done
  change k = 0 at done
  subst k
  cpp_vc_run
  exact ⟨⟨_,rfl⟩,rfl,(suffix 0).finish xs⟩

#print axioms clearAll

end Theseus.Tests.InspectErase
