import Theseus.Library.Mini.NoGrowSteps
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library.Mini

variable {s : Site} {q : Library.Mini.State} {m : Memory}

example : NoGrowth program concrete := noGrowth linked

-- Both methods permit requests at the exact boundary, including zero.
example (h : Ready m s q) :
    Library.Method.Observation program m s.loc reserveName (.val "d28" q.cap) .unit ∧
    Library.Method.Observation program m s.loc reserveMoveName (.val "d29" q.cap) .unit :=
  ⟨reserve_same linked h (Int.le_refl _),reserve_move_same linked h (Int.le_refl _)⟩

-- A request above capacity cannot use this contract. The source guard
-- evaluates true even for the smallest such request.
example (h : Ready m s q) (room : q.cap < limit) :
    let arg := Library.Method.Arg.val "d28" ((q.cap : Int)+1)
    let mem := localMem s arg m
    Fits ((q.cap : Int)+1) ∧ Eval program Source.copyTest mem (boolean true) mem := by
  intro arg mem
  have result : Eval program Source.copyTest mem (boolean ((q.cap : Int)+1 > q.cap)) mem :=
    Eval.binary (x := (q.cap : Int)+1) (y := q.cap) (Library.Method.val h.runtime)
      ((h.vector.inside (arg := arg) (by change "d28" ≠ "this"; decide)).loadCapacity _)
      rfl rfl rfl rfl
  rw [decide_eq_true (by omega : (q.cap : Int)+1 > q.cap)] at result
  exact ⟨by unfold limit at room; unfold Fits; omega,result⟩
