import Theseus.Library.Mini.HistoryScript
import Theseus.Library.Mini.ClientPush

/-! Deterministic projection of the history for an unrestricted growth
plan. Requests beyond the implementation limit throw and are caught.
A clear operation never shrinks the table. -/
namespace Theseus.Library.Mini.History
open Logic Caller

def request (cap n : Nat) := if n ≤ limit then max cap n else cap
def update (cap : Nat) (line : Line) :=
  match line.action with
  | .reserve _ n _ => request cap n
  | _ => cap

private theorem counted_unlimited (d : Int) (xs : List Item) :
    ∃ z, counted (unlimited d) xs = unlimited z := by
  unfold counted
  induction xs.reverse generalizing d with
  | nil => exact ⟨d,rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons,Budget.record]
    split
    · exact ih (d+1)
    · exact ih d

variable {base : Nat} {q u : State} {b : Budget} {d : Int} {r : Record}

private theorem reserve_update {move : Bool} {n : Nat}
    (step : Step base (.reserve move n) q (unlimited d) u b r) :
    u.cap = request q.cap n ∧ ∃ z, b = unlimited z := by
  cases step with
  | small le => exact ⟨by unfold request;split <;> omega,d,rfl⟩
  | excessive gt => exact ⟨by unfold request;split <;> omega,d,rfl⟩
  | table _ no | moveTable _ _ no => exact absurd no (by change (-1 : Int) ≠ 0;decide)
  | copied op _ bill _ _ cap =>
    cases op with
    | reserve gt le =>
      rw [show _ = unlimited d from paid bill]
      exact ⟨by unfold request;split <;> omega,counted_unlimited _ _⟩
  | copyFail _ _ _ _ _ bill no =>
    rw [show _ = unlimited d from paid bill] at no
    cases no with
    | allocation zero | copy _ zero => exact absurd zero (by change (-1 : Int) ≠ 0;decide)
  | moveFail _ _ _ denied _ _ _ =>
    exact (denied (.inl (by change (-1 : Int) < 0;decide))).elim
  | moved gt le _ _ _ cap =>
    rw [show Relocate.pay (unlimited d) (q.size+1) = unlimited d from rfl]
    exact ⟨by unfold request;split <;> omega,counted_unlimited _ _⟩

private theorem high_step {line : Line}
    (step : Step base line.op q (unlimited d) u b r) :
    u.cap = update q.cap line ∧ ∃ z, b = unlimited z := by
  rcases line with ⟨id,pos,action⟩
  cases action with
  | size | capacity =>
    simp only [Line.op] at step
    cases step <;> try contradiction
    exact ⟨rfl,d,rfl⟩
  | clear =>
    simp only [Line.op] at step
    cases step <;> try contradiction
    exact ⟨rfl,counted_unlimited _ _⟩
  | reserve => exact reserve_update step

theorem Trace.capacity {s : Site} {m out : Memory} {lines : List Line} {rs : List Record}
    (h : Trace s m q (unlimited d) (lines.map Line.op) out u b rs) :
    u.cap = lines.foldl update q.cap := by
  induction lines generalizing m q d rs with
  | nil => cases h; rfl
  | cons l ls ih =>
    cases h with
    | cons step _ _ rest =>
      obtain ⟨cap,z,rfl⟩ := high_step (line := l) step
      rw [List.foldl_cons,← cap]
      exact ih rest

end Theseus.Library.Mini.History
