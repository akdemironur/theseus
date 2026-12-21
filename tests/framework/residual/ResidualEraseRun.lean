import ResidualErase
import Theseus.Framework.Normalize

/-! Check the same all-length loop and the full open operation in each
mode. The antecedents do not supply test evaluation or an iteration. -/
noncomputable section
namespace ResidualCases.Erase
open Theseus Framework Framework.Buffer Logic Logic.Indexed
open InvokeCases Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Sweep : Prop :=
  ∀ (c : Input) (xs : List Int) (j : Nat), xs.length ≤ 2147483647 → j ≤ xs.length →
    Runs erase c (locals c j) 2 (state xs j) [sweep]
      (fun env n ys => env = locals c 0 ∧ n = 2 ∧ ys = List.replicate xs.length 0)

abbrev Goal := Contract erase "_Z9clear_allPii" (fun xs => xs.length ≤ 2147483647)
  (fun _ => 2) (fun xs => List.replicate xs.length 0)

theorem complete (run : Sweep) : Goal := by
  cpp_range_enter target
  intro c xs _ small _
  apply Runs.block
  intro store cur R k vs w Φ f next
  have path := run c xs xs.length small (Nat.le_refl _)
  unfold state at path
  rw [(Invoke.suffix 0).start xs] at path
  apply path store cur R k vs w Φ f
  rintro _ _ _ _ _ ⟨rfl,rfl,rfl⟩ f'
  exact next _ _ _ _ _ ⟨_,_,rfl,Runs.done ⟨⟨_,rfl⟩,rfl,rfl⟩⟩ f'

/-- Reconstruct with the initial statement or the true loop-test back
edge. In both cases evaluate the test in the current lexical frame. -/
local macro "run_clear " start:term:arg enter:term:arg : tactic =>
  `(tactic| (
    apply complete
    intro c xs j small bound store cur R k vs w Φ f next
    suffices ∀ initial : Bool, Holds c (state xs j) store ∗ R ⊢
        wp erase (.live (entry initial ++ k) vs cur) w Φ by exact this true
    intro initial
    induction j generalizing initial store cur with
    | zero =>
      apply Indexed.inspect Holds.values
      intro vals
      refine dispatch $start initial (b := false) (evaluates c xs 0 _ _ _ f vals) rfl ?_
      exact next _ _ _ _ _ ⟨rfl,rfl,(Invoke.suffix 0).finish xs⟩ f
    | succ j ih =>
      apply Indexed.inspect Holds.values
      intro vals
      refine dispatch $start initial (b := true) (evaluates c xs (j+1) _ _ _ f vals) rfl ?_
      refine $enter (k := .again test body .skip :: k) ?_
      apply writes c xs j small bound store cur.enter R (.leave :: .again test body .skip :: k)
        vs w Φ f.enter
      intro env' used' ys' store' cur' result f'
      obtain ⟨eqEnv,eqCost,eqState⟩ := result
      subst env' used' ys'
      apply To.wp (To.leave f'.noDtor)
      apply To.wp (Segment.one (t := .live (.exec .skip :: (back ++ k)) vs cur'.leave) rfl rfl)
      apply To.wp (Exec.skip _ _)
      exact ih (Nat.le_of_succ_le bound) store' cur'.leave f'.leave false))

cost_theorem direct : Goal := by
  cpp_count_terms => run_clear directGuard directEnter

cost_theorem normalized : Goal := by
  cpp_share_terms => run_clear directGuard directEnter

cost_theorem specialized : Goal := by
  cpp_count_terms => run_clear tableGuard tableEnter

#print axioms direct
#print axioms normalized
#print axioms specialized
end ResidualCases.Erase
end
