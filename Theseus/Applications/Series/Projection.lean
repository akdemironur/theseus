import Theseus.Library.Mini.HistoryEntry
import Theseus.Library.Mini.ClientPush

/-! Observations with an unrestricted plan. Derive both projections
directly from public operation transitions, including caught refusals. -/
namespace Theseus.Applications.Series
open Library Mini Mini.History Mini.Caller

def surviving (n : Nat) (line : Line) : Nat :=
  match line.action with
  | .clear => 0
  | _ => n

private theorem released (xs : List Item) (d : Int) :
    ∃ z, counted (unlimited d) xs = unlimited z := by
  unfold counted
  induction xs.reverse generalizing d with
  | nil => exact ⟨d,rfl⟩
  | cons _ _ ih =>
    simp only [List.foldl_cons,Budget.record]
    split
    · exact ih (d+1)
    · exact ih d

variable {base : Nat} {q u : Mini.State} {b : Budget} {d : Int} {r : History.Record}

theorem reservation {move : Bool} {n : Nat}
    (effect : History.Step base (.reserve move n) q (unlimited d) u b r) :
    u.size = q.size ∧ u.cap = request q.cap n ∧ ∃ z, b = unlimited z := by
  cases effect with
  | small _ | excessive _ =>
    exact ⟨rfl,by unfold request; split <;> omega,d,rfl⟩
  | table _ no | moveTable _ _ no => exact absurd no (by change (-1 : Int) ≠ 0; decide)
  | copied op _ successful len _ _ =>
    cases op with
    | reserve gt le =>
      rw [show _ = unlimited d from paid successful]
      exact ⟨len,by unfold request; split <;> omega,released _ _⟩
  | copyFail _ _ _ _ _ successful refused =>
    rw [show _ = unlimited d from paid successful] at refused
    cases refused with
    | allocation zero | copy _ zero => exact absurd zero (by change (-1 : Int) ≠ 0; decide)
  | moveFail _ _ _ denied _ _ _ =>
    exact (denied (.inl (by change (-1 : Int) < 0; decide))).elim
  | moved _ _ _ len _ _ =>
    exact ⟨len,by unfold request; split <;> omega,released _ _⟩

theorem project (line : Line)
    (effect : History.Step base line.op q (unlimited d) u b r) :
    u.size = surviving q.size line ∧ u.cap = update q.cap line ∧ ∃ z, b = unlimited z := by
  rcases line with ⟨id,pos,act⟩
  cases act with
  | size =>
    change History.Step base .size q (unlimited d) u b r at effect
    cases effect <;> first | contradiction | exact ⟨rfl,rfl,d,rfl⟩
  | capacity =>
    change History.Step base .capacity q (unlimited d) u b r at effect
    cases effect <;> first | contradiction | exact ⟨rfl,rfl,d,rfl⟩
  | clear =>
    change History.Step base .clear q (unlimited d) u b r at effect
    cases effect <;> first | contradiction | exact ⟨rfl,rfl,released _ _⟩
  | reserve => exact reservation effect

end Theseus.Applications.Series
