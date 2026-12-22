import Tasks

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

-- The checked paths use the actual imported stores. Each path must match its
-- independently proved successor and still discharge frame, rank and slots.
set_option maxRecDepth 8192 in
theorem result : Claim program := by
  apply Mutable.implement selected (by decide) (by decide)
  intro c xs key len dom room
  unfold allowed at dom
  have arity : (layout c.base xs.length key).length = 2 := rfl
  refine ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, ?_⟩
  mut_sweep writes xs key
  mut_ready "loop"
  cpp_range_loop (inferred xs key) (xs, 0, 0, xs.length, 0)
  all_goals simp only [inferred, inv, outside, writes, allCells]
  · mut_unpack
    mut_pure
  · intro s valid
    mut_unpack
    mut_sweep writes xs key
  · intro s valid progress
    mut_unpack
    mut_sweep writes xs key
    mut_ready "branch"
    apply Runs.branch (cell s.1 s.2.2.1 < 1)
    case guard => mut_sweep writes xs key
    case positive =>
      intro red
      by_cases coincident : s.2.1 = s.2.2.1
      cpp_inspect -- @9 before
      all_goals mut_sweep writes xs key
      cpp_inspect -- @13 after
      all_goals
        mut_ready "successor"
        refine ⟨(App.swap s.1 s.2.1 s.2.2.1, s.2.1 + 1, s.2.2.1 + 1,
          s.2.2.2.1, cell s.1 s.2.1), ?_, ?_, rfl, rfl, rfl⟩
        · refine ⟨?_, ?_, TaskResults.Red xs s.1 s.2.1 s.2.2.1 s.2.2.2.1
            dom valid.2.2 (by omega) red⟩
          all_goals unfold App.swap; mut_pure
        · dsimp only
          omega
    case negative =>
      intro notRed
      mut_sweep writes xs key
      mut_ready "branch"
      apply Runs.branch (cell s.1 s.2.2.1 < 2)
      case guard => mut_sweep writes xs key
      case positive =>
        intro white
        mut_sweep writes xs key
        mut_ready "successor"
        refine ⟨(s.1, s.2.1, s.2.2.1 + 1, s.2.2.2.1, s.2.2.2.2), ?_, ?_, rfl, rfl, rfl⟩
        · exact ⟨valid.1, valid.2.1, TaskResults.White xs s.1 s.2.1 s.2.2.1 s.2.2.2.1
            dom valid.2.2 (by omega) notRed white⟩
        · dsimp only
          omega
      case negative =>
        intro blue
        mut_sweep writes xs key
        mut_ready "successor"
        refine ⟨(App.swap s.1 (s.2.2.2.1 - 1) s.2.2.1, s.2.1, s.2.2.1,
          s.2.2.2.1 - 1, cell s.1 (s.2.2.2.1 - 1)), ?_, ?_, ?_, rfl, rfl⟩
        · refine ⟨?_, ?_, TaskResults.Blue xs s.1 s.2.1 s.2.2.1 s.2.2.2.1
            dom valid.2.2 (by omega) notRed blue⟩
          all_goals unfold App.swap; mut_pure
        · dsimp only
          omega
        · repeat rw [predIndex (by omega)] <;> try rfl
  · intro s valid done
    mut_unpack
    mut_sweep writes xs key
    all_goals simp only [post]
    all_goals mut_pure

end App
