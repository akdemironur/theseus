import SeriesInstall
import Theseus.Framework.Physical

/-! The projected writes occur inside the activation, after the three
    reservations and before the caller's automatic cleanup. No body
    step allocates or retires a slot. -/
namespace Theseus.Tests.SeriesSchedule
open Logic Logic.Indexed RecurrenceSeries Framework.Physical InferSeries

def updates (e : Env) : List Atom :=
  [.write e.vars.total e.vars.gy,.write e.vars.counter e.vars.gx]

def script (e : Env) : Nat → List Atom
  | 0 => []
  | i+1 => script e i ++ updates e

def inside (e : Env) : Atom → Prop
  | .write a _ => e.vars.writes a.block
  | _ => False

def permitted (e : Env) (xs : List Atom) := ∀ op ∈ xs, inside e op

def Recorded (e : Env) (i : Nat) (m out : Memory) :=
  (i = 0 ∧ m = out) ∨ Edits m out (script e i)

variable {m u out : Memory} {e : Env} {i : Nat} {x : Int} {xs : List Atom}

theorem writesAt (step : Tick e x m out) : Edits m out (updates e) := by
  cases step with
  | @sumThenCount b c y sum count =>
    exact (Edits.write (w := .num (y + RecurrenceCases.series.pair.input.eval x)) sum trivial).thenDo
      (Edits.write (w := .num (x+2)) count trivial)

theorem push (past : Recorded e i m u) (step : Tick e x u out) : Recorded e (i+1) m out := by
  right
  rw [script]
  rcases past with ⟨rfl,rfl⟩|path
  · exact writesAt step
  · exact path.thenDo (writesAt step)

theorem allowed (e : Env) (i : Nat) : permitted e (script e i) := by
  induction i with
  | zero => simp [permitted,script]
  | succ i ih =>
    intro op member
    rw [script] at member
    rcases List.mem_append.mp member with left|right
    · exact ih op left
    · simp only [updates,List.mem_cons,List.not_mem_nil,or_false] at right
      rcases right with rfl|rfl
      · exact .inr rfl
      · exact .inl rfl

theorem shape (proof : Edits m out xs) (ok : permitted e xs) :
    Changes m out 0 e.vars.writes := by
  induction proof with
  | read => exact False.elim (ok _ List.mem_cons_self)
  | @write m a b g t v w slot _ => exact Changes.write slot w (ok _ List.mem_cons_self)
  | release => exact False.elim (ok _ List.mem_cons_self)
  | spend => exact False.elim (ok _ List.mem_cons_self)
  | thenDo _ _ one two =>
    exact (one (fun x h => ok x (List.mem_append.mpr (.inl h)))).trans
      (two (fun x h => ok x (List.mem_append.mpr (.inr h))))

theorem outside {j : Nat} (ne : ¬ e.vars.writes j) (i : Nat) :
    (Projection.block j).blocked (script e i) = false := by
  have left : j ≠ e.vars.counter.block := fun h => ne (.inl h)
  have right : j ≠ e.vars.total.block := fun h => ne (.inr h)
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [script,Projection.append,ih]
    simp [updates,Projection.blocked,affected,writes,released,left,right]

theorem frame (history : Recorded e i m out) : Changes m out 0 e.vars.writes := by
  rcases history with ⟨_,rfl⟩|path
  · exact Changes.refl _ _
  have fresh := shape path (allowed e i)
  exact { fresh with same := fun j lt ne => path.frame.protect _ (outside ne i) lt }

def ledger : Ledger where
  valid := Recorded
  start := .inl ⟨rfl,rfl⟩
  next := push
  finish := frame

theorem accounting (e : Env) (i : Nat) :
    (writes (script e i)).length = 2*i ∧ spent (script e i) = 0 ∧ released (script e i) = [] := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    simp only [script,updates,writes,spent,released,List.filterMap_append,
      List.map_append,List.sum_append,List.length_append] at ih ⊢
    obtain ⟨w,t,r⟩ := ih
    rw [w,t,r]
    simp
    omega

#print axioms frame
#print axioms accounting
end Theseus.Tests.SeriesSchedule
