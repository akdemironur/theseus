import Theseus.Framework.AuxiliaryBinary
import Theseus.Framework.TreeMeasure

/-! The visit schedule retains physical offsets and the final null visits.
Its length supplies a ranking function for a real pending forest. -/
namespace Theseus.Tests.AuxiliaryTree
open Framework Framework.Tree

def emitVisits (t : Shape) (k : Nat) (pending : List Task) : List Task :=
  match t with
  | .empty => ⟨.empty,k⟩ :: pending
  | .fork l r => ⟨.fork l r,k⟩ ::
    emitVisits r (k+2+2*l.count) (emitVisits l (k+2) pending)

def agenda : List Task → List Task
  | [] => []
  | a :: tasks => emitVisits a.tree a.offset [] ++ agenda tasks

theorem concat (t : Shape) (k : Nat) (u : Shape) (j : Nat) :
    emitVisits t k (emitVisits u j []) = emitVisits t k [] ++ emitVisits u j [] := by
  fail_if_success cpp_aux_lookup
  fail_if_success cpp_aux
  cpp_aux_binary

theorem pop {a : Task} {tasks next : List Task} (e : Edge (a::tasks) next) :
    agenda (a::tasks) = a :: agenda next := by
  cases e with
  | skip => rfl
  | visit => simp only [agenda,emitVisits,concat,List.cons_append,List.append_assoc,left,right]

def metric : Measure where
  score tasks := (agenda tasks).length
  active := by
    intro tasks
    cases tasks with
    | nil => simp [agenda]
    | cons a tasks =>
      obtain ⟨shape,k⟩ := a
      cases shape <;> simp [agenda,emitVisits]
  decrease := by
    intro t seen tasks next _ h
    cases tasks with
    | nil => cases h
    | cons a rest =>
      rw [pop h, List.length_cons]
      exact Nat.lt_succ_self _

#print axioms concat
#print axioms pop
#print axioms metric
end Theseus.Tests.AuxiliaryTree
