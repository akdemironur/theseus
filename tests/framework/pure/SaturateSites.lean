import tests.framework.pure.Sites
import Theseus.Library.IntList.ReverseStep

/-!
The two pure boundaries are the queue lookup after advancing the head
and the node identity in the reversal loop. Stateful execution, bounds,
casts and the disjointness invariant stay outside the equality language.
-/
namespace Theseus.Tests.Islands
open Logic Library.Circular Library.Queue PureSites

def Advance := ∀ n, 0 < n → ∀ h i, slot n (slot n h 1) i = slot n h (i+1)

variable {p : Program} {m : Memory}

namespace Pop
variable {s : Site} {q : Buffer Int} {n : Nat} {x : Int} {xs : List Int}

/-- The physical array index is transported using the original extent,
not an implicit change of dependent type by normalization. -/
def physical (extent : q.cells.length = n) (pos : 0 < n) (h i : Nat) : Fin q.cells.length :=
  Fin.cast extent.symm ⟨slot n h i,Nat.mod_lt _ pos⟩

theorem index (advance : Advance) (rep : Represents q n (x::xs)) (i : Nat) :
    physical rep.extent rep.positive q.advance.head i =
    physical rep.extent rep.positive q.head (i+1) := by
  apply Fin.ext
  change slot n (slot q.capacity q.head 1) i = slot n q.head (i+1)
  rw [rep.capacity]
  exact advance n rep.positive q.head i

theorem after (advance : Advance) (rep : Represents q n (x::xs)) :
    Represents q.advance n xs := by
  refine ⟨rep.extent,rep.capacity,?_,?_,?_,?_⟩
  · change slot q.capacity q.head 1 < n
    rw [rep.capacity]
    exact Nat.mod_lt _ rep.positive
  · simp only [Buffer.advance,rep.count,List.length_cons,Nat.add_sub_cancel]
  · have := rep.bound
    rw [List.length_cons] at this
    omega
  · intro i hi
    let read := fun j : Fin q.cells.length => q.cells[j.val]?
    have same := congrArg read (index advance rep i)
    exact same.trans ((rep.atIndex (i+1) (by simpa using hi)).trans List.getElem?_cons_succ)

def VC (p : Program) (m : Memory) (q : Buffer Int) (n : Nat) (xs : List Int) :=
  p.funcs.find? (·.name == popName) = some Library.Queue.Source.pop ∧
  Eval p Library.Queue.Source.nextHead m (.num q.advance.head) m ∧
  integerOp .int "-" q.count 1 = .ok (.num ↑(q.count-1)) ∧
  Represents q.advance n xs

theorem checked (advance : Advance) (link : Header.Linked library p) (inside : Inside m s q)
    (rep : Represents q n (x::xs)) (limit : n ≤ 1073741824) : VC p m q n xs := by
  have bounds : Bound := by intro n h i head count cap; omega
  obtain ⟨_,pop,_,take⟩ := queue bounds link inside rep limit
  obtain ⟨next,_,decr⟩ := take (by rw [rep.count,List.length_cons]; omega)
  exact ⟨pop,next,decr,after advance rep⟩

end Pop

namespace Reverse
open Library.IntList

def Progress := ∀ (node : Node) (todo done : List Node),
  (node :: todo).reverse ++ done = todo.reverse ++ node :: done

variable {s : Library.IntList.Site} {node : Node} {todo done all : List Node} {holes : Nat}

/-- Stitch all links using the same boundary equality and the primitive
transfer and publication rules. Node identity includes the payload. -/
theorem stitchReady (progress : Progress) (turn : Turn m s todo done) :
    Ready (stitch m s todo done) s (todo.reverse ++ done) := by
  induction todo generalizing m done with
  | nil => exact turn.finish
  | cons node todo ih =>
    rw [progress,stitch]
    exact ih turn.step

def VC (p : Program) (m : Memory) (s : Library.IntList.Site)
    (node : Node) (todo done all : List Node) (holes : Nat) : Prop :=
  p.funcs.find? (·.name == reverseName) = some Library.IntList.Source.reverse ∧
  Stable.Exec p (.block Library.IntList.Source.revSteps) (stage m s done holes)
    (stage (Library.IntList.flip m s node todo done) s (node::done) (holes+1)) ∧
  Turn (Library.IntList.flip m s node todo done) s todo (node::done) ∧
  todo.reverse ++ node::done = all.reverse ∧
  (todo.reverse ++ node::done).Perm ((node::todo) ++ done) ∧
  (∀ j, inside todo j → ¬inside (node::done) j) ∧
  Ready (stitch m s (node::todo) done) s all.reverse

theorem checked (progress : Progress) (link : Header.Linked Library.IntList.library p)
    (turn : Turn m s (node::todo) done) (space : m.blocks.size + 2 + holes < 2^31)
    (order : (node::todo).reverse ++ done = all.reverse) :
    VC p m s node todo done all holes := by
  refine ⟨Library.IntList.Source.reverse_def link, reverse_step turn space, turn.step,
    (progress node todo done).symm.trans order,?_,turn.step.apart,?_⟩
  · rw [← progress]
    exact List.Perm.append_right done (List.reverse_perm _)
  · rw [← order]
    exact stitchReady progress turn

end Reverse
end Theseus.Tests.Islands
