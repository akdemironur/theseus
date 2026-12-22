import Spec

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

def plan (xs : List Int) : Loop Nat where
  valid i := i ≤ xs.length
  slots _ := 6
  locals i := [0, ↑xs.length, ↑i, 0, ↑xs.length]
  data i := List.replicate i 0 ++ xs.drop i
  rank i := xs.length - i

theorem step (xs : List Int) (i : Nat) (h : i < xs.length) :
    ((plan xs).data i).set i 0 = (plan xs).data (i+1) := by
  change (List.replicate i 0 ++ xs.drop i).set i 0 = List.replicate (i+1) 0 ++ xs.drop (i+1)
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons h, List.set_cons_zero, List.replicate_succ']
  simp

theorem width (xs : List Int) (i : Nat) (h : i ≤ xs.length) :
    ((plan xs).data i).length = xs.length := by
  simp [plan]
  omega

theorem result : Claim program := by
  apply Mutable.implement selected (by decide) (by decide)
  intro c xs key len dom room
  unfold allowed at dom
  have arity : (layout c.base xs.length key).length = 2 := rfl
  refine ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, ?_⟩
  mut_sweep writes xs key
  mut_ready "loop"
  cpp_range_loop (plan xs) 0
  · simp [plan]
  · intro i valid
    change i ≤ xs.length at valid
    mut_sweep writes xs key
    change (↑xs.length : Int) > ↑i ↔ 0 < xs.length - i
    omega
  · intro i valid progress
    change i ≤ xs.length at valid
    change 0 < xs.length - i at progress
    mut_sweep writes xs key
    all_goals try solve | rw [width _ _ valid]; omega
    mut_sweep writes xs key
    mut_ready "successor"
    refine ⟨i+1, ?_, ?_, rfl, rfl, step xs i (by omega)⟩
    · change i+1 ≤ xs.length
      omega
    · change xs.length - (i+1) < xs.length - i
      omega
  · intro i valid done
    change i ≤ xs.length at valid
    change xs.length - i = 0 at done
    have eq : i = xs.length := by omega
    subst i
    mut_sweep writes xs key
    all_goals simp [post, outside, writes, allCells, Each, plan]

end App
