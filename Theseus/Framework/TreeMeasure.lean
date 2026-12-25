import Theseus.Framework.TreeContract

/-! A checked choice of measure for the pending forest. The two
one-step examples constrain coefficients. The proof of admissibility
quantifies over all legal edges and arbitrary pending tails. -/
namespace Theseus.Framework.Tree

structure Measure where
  score : List Task → Nat
  active : ∀ tasks, 0 < tasks.length ↔ 0 < score tasks
  decrease : ∀ {t seen tasks next}, Valid t seen tasks → Edge tasks next →
    score next < score tasks

def explicit : Measure :=
  ⟨rank,positive,fun h e => by rw [progress h e]; exact Nat.lt_succ_self _⟩

private def weighted (weight : Nat) (tasks : List Task) := weight*mass tasks + tasks.length

def nullTask : Task := ⟨.empty,3⟩
def leafTask : Task := ⟨.fork .empty .empty,1⟩

private def test (weight : Nat) :=
  decide (weighted weight [] < weighted weight [nullTask]) &&
  decide (weighted weight [nullTask,nullTask] < weighted weight [leafTask])

def search (budget : Nat) := (List.range (min budget 5)).find? test

theorem threshold {w budget : Nat} (found : search budget = some w) : 1 < w := by
  have ok := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
    (show test w = true from List.find?_some found)).2
  simp [weighted,nullTask,leafTask,mass,Shape.count] at ok
  omega

def inferred {w budget : Nat} (found : search budget = some w) : Measure where
  score := weighted w
  active tasks := by
    cases tasks <;> simp only [weighted,List.length_cons,List.length_nil,mass,Nat.mul_zero]
    omega
  decrease := by
    intro t seen tasks next _ edge
    have enough := threshold found
    cases edge with
    | skip => simp [weighted,mass,Shape.count]
    | @visit tasks l r k =>
      have step :
          mass (⟨.fork l r,k⟩::tasks) = mass (right l r k :: left l k :: tasks)+1 := by
        simp only [mass,Shape.count,left,right]
        omega
      simp only [weighted,step,Nat.mul_add,Nat.mul_one,List.length_cons]
      omega

theorem selected : search 5 = some 2 := rfl
def automatic := inferred selected

theorem same (tasks : List Task) : automatic.score tasks = explicit.score tasks := rfl

theorem Measure.stop {t seen tasks} (m : Measure) (h : Valid t seen tasks)
    (done : m.score tasks = 0) : tasks = [] ∧ seen = t.count := by
  have atEnd := (m.active tasks).symm.trans (positive tasks)
  exact h.stop (by omega)

def measured (m : Measure) (t : Shape) : Buffer.Loop Cursor :=
  {plan t with rank := fun a => m.score a.2}

end Theseus.Framework.Tree
