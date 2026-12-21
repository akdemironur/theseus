import Theseus.Framework.Tree

/-! The pending forest is represented in reverse order in the stack.
Every popped slot is cleared before use, including on null edges.
A nonempty task consumes one node and creates two pending tasks. -/
namespace Theseus.Framework.Tree

def mass : List Task → Nat
  | [] => 0
  | a :: rest => a.tree.count + mass rest

def rank (tasks : List Task) := 2*mass tasks + tasks.length

def stack (t : Shape) (tasks : List Task) :=
  tasks.reverse.map Task.link ++ List.replicate (capacity t - tasks.length) 0

def arena (t : Shape) (tasks : List Task) := stack t tasks ++ table t

def initial (t : Shape) : List Task := [⟨t,capacity t⟩]

structure Valid (t : Shape) (seen : Nat) (tasks : List Task) : Prop where
  small : small t
  locations : ∀ a ∈ tasks, Located t a
  count : seen + mass tasks = t.count
  depth : tasks.length ≤ seen+1

variable {t l r : Shape} {a : Task} {tasks : List Task} {seen k : Nat}

theorem beginAt (ok : small t) : Valid t 0 (initial t) := by
  refine ⟨ok,?_,by simp [initial,mass],Nat.le_refl _⟩
  intro a inList
  simp only [initial,List.mem_singleton] at inList
  exact inList.symm ▸ root_at _

theorem seed (t : Shape) : arena t (initial t) = entry t := by
  simp [arena,stack,initial,capacity,entry,Task.link]

theorem rootRank (t : Shape) : rank (initial t) = 2*t.count+1 := by
  simp [rank,initial,mass]

theorem positive (tasks : List Task) : 0 < tasks.length ↔ 0 < rank tasks := by
  cases tasks <;> simp only [rank,List.length_cons,List.length_nil,mass] <;> omega

theorem Valid.fits (h : Valid t seen tasks) : tasks.length ≤ capacity t := by
  have count := h.count
  have depth := h.depth
  unfold capacity
  omega

theorem Valid.stop (h : Valid t seen tasks) (endAt : rank tasks = 0) :
    tasks = [] ∧ seen = t.count := by
  have len := positive tasks
  have clear : tasks = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨clear,by simpa [clear,mass] using h.count⟩

theorem Valid.head (h : Valid t seen (a::tasks)) : Located t a :=
  h.locations a (List.mem_cons_self ..)

theorem Valid.skip (h : Valid t seen (⟨.empty,k⟩::tasks)) :
    Valid t seen tasks ∧ rank (⟨.empty,k⟩::tasks) = rank tasks+1 := by
  have cost := h.count
  have depth := h.depth
  simp only [mass,Shape.count,List.length_cons] at cost depth
  exact ⟨⟨h.small,fun a ha => h.locations a (List.mem_cons_of_mem _ ha),by omega,by omega⟩,
    by simp [rank,mass,Shape.count,Nat.add_assoc]⟩

theorem Valid.visit (h : Valid t seen (⟨.fork l r,k⟩::tasks)) :
    Valid t (seen+1) (right l r k :: left l k :: tasks) ∧
      rank (⟨.fork l r,k⟩::tasks) = rank (right l r k :: left l k :: tasks)+1 := by
  obtain ⟨onLeft,onRight⟩ := h.head.descend
  have cost := h.count
  have depth := h.depth
  refine ⟨⟨h.small,?_,?_,?_⟩,?_⟩
  · intro a member
    simp only [List.mem_cons] at member
    rcases member with rfl|rfl|mem
    · exact onRight
    · exact onLeft
    · exact h.locations a (List.mem_cons_of_mem _ mem)
  all_goals simp only [mass,Shape.count,List.length_cons,rank,left,right] at cost depth ⊢; omega

theorem stackSize (room : tasks.length ≤ capacity t) : (stack t tasks).length = capacity t := by
  simp only [stack,List.length_append,List.length_map,List.length_reverse,List.length_replicate]
  omega

theorem remove (room : tasks.length < capacity t) (a : Task) :
    (arena t (a::tasks))[tasks.length]? = some a.link ∧
      (arena t (a::tasks)).set tasks.length 0 = arena t tasks := by
  have len : (tasks.reverse.map Task.link).length = tasks.length := by simp
  have eq : arena t (a::tasks) = tasks.reverse.map Task.link ++
      (a.link :: (List.replicate (capacity t - (tasks.length+1)) 0 ++ table t)) := by
    simp [arena,stack]
  rw [eq]
  constructor
  · rw [List.getElem?_append_right (by omega),len,Nat.sub_self]; rfl
  · rw [List.set_append_right _ _ (by omega),len,Nat.sub_self]
    unfold arena stack
    rw [show capacity t-tasks.length = capacity t-(tasks.length+1)+1 by omega,
      List.replicate_succ,List.append_assoc]
    rfl

theorem insert (room : tasks.length < capacity t) (a : Task) :
    (arena t tasks)[tasks.length]? = some 0 ∧
      (arena t tasks).set tasks.length a.link = arena t (a::tasks) := by
  have len : (tasks.reverse.map Task.link).length = tasks.length := by simp
  have eq : arena t tasks = tasks.reverse.map Task.link ++
      (0 :: (List.replicate (capacity t - (tasks.length+1)) 0 ++ table t)) := by
    unfold arena stack
    rw [show capacity t-tasks.length = capacity t-(tasks.length+1)+1 by omega,
      List.replicate_succ,List.append_assoc]
    rfl
  rw [eq]
  constructor
  · rw [List.getElem?_append_right (by omega),len,Nat.sub_self]; rfl
  · rw [List.set_append_right _ _ (by omega),len,Nat.sub_self]
    simp [arena,stack]

theorem finish (t : Shape) :
    (arena t [])[0]? = some 0 ∧ (arena t []).set 0 t.count = result t := by
  simp [arena,stack,capacity,List.replicate_succ,result]

/-- The physical stack size grows at some steps. The proof of strict
decrease uses the remaining forest and still counts null visits. -/
inductive Edge : List Task → List Task → Prop
  | skip {tasks : List Task} {k : Nat} : Edge (⟨.empty,k⟩::tasks) tasks
  | visit {tasks : List Task} {l r : Shape} {k : Nat} :
      Edge (⟨.fork l r,k⟩::tasks) (right l r k :: left l k :: tasks)

theorem progress {next : List Task} (state : Valid t seen tasks) (h : Edge tasks next) :
    rank tasks = rank next+1 := by
  cases h
  · exact state.skip.2
  · exact state.visit.2

end Theseus.Framework.Tree
