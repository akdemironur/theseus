import Std

/-! Mathematical interface of a bounded FIFO. A pop request supplies the old
output cell value, so the empty case can specify precisely what survives.
A caller observes each answer as well as the final contents. -/

namespace Theseus.Library

variable {α σ Op Result : Type}

/-- Fold operations in call order, preserving every reply, including failures. -/
def history (step : σ → Op → Result × σ) (s : σ) : List Op → List Result × σ
  | [] => ([], s)
  | op :: ops =>
    let (a, s') := step s op
    let (as, s'') := history step s' ops
    (a :: as, s'')

/-- A forward simulation preserving individual observations also preserves
the complete observation sequence and the relation on final states. -/
theorem history_refinement {τ : Type} (step : σ → Op → Result × σ)
    (spec : τ → Op → Result × τ) (R : σ → τ → Prop)
    (refineStep : ∀ {s t}, R s t → ∀ op,
      (step s op).1 = (spec t op).1 ∧ R (step s op).2 (spec t op).2)
    {s t} (h : R s t) (ops : List Op) :
    (history step s ops).1 = (history spec t ops).1 ∧
    R (history step s ops).2 (history spec t ops).2 := by
  induction ops generalizing s t with
  | nil => exact ⟨rfl, h⟩
  | cons op ops ih =>
    obtain ⟨answer, next⟩ := refineStep h op
    obtain ⟨tail, final⟩ := ih next
    exact ⟨congr (congrArg List.cons answer) tail, final⟩

namespace Fifo

inductive Request (α : Type) where
  | push (value : α)
  | pop (out : α)
  | size
  deriving DecidableEq

inductive Answer (α : Type) where
  | pushed (success : Bool)
  | popped (success : Bool) (out : α)
  | size (count : Nat)
  deriving DecidableEq

def step (n : Nat) (xs : List α) : Request α → Answer α × List α
  | .push x => if xs.length < n then (.pushed true, xs ++ [x]) else (.pushed false, xs)
  | .pop out => match xs with
    | [] => (.popped false out, [])
    | x :: rest => (.popped true x, rest)
  | .size => (.size xs.length, xs)

theorem capacity {n : Nat} {xs : List α} (h : xs.length ≤ n) (op : Request α) :
    (step n xs op).2.length ≤ n := by
  cases op with
  | push x => simp only [step]; split <;> simp_all <;> omega
  | pop out => cases xs <;> simp_all [step] <;> omega
  | size => exact h

theorem history_capacity {n : Nat} {xs : List α} (h : xs.length ≤ n) (ops : List (Request α)) :
    (history (step n) xs ops).2.length ≤ n := by
  induction ops generalizing xs with
  | nil => exact h
  | cons op _ ih => exact ih (capacity h op)

end Fifo
end Theseus.Library
