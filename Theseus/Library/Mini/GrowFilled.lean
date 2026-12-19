import Theseus.Library.Mini.GrowInput
import Theseus.Library.Mini.GrowLastSuccess
import Theseus.Library.Mini.GrowLastFailure

/-! Before the assignment every desired value has been copied, or
every new lifetime has ended apart from the exception. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def Filled (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Option Item) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  let g := temp m s q n (arg last)
  ∃ (mid : Memory) (v : State) (paid : Budget), Pending g mid v paid q.size ∧
    Copy.Passed (b.spend .allocation) v.size paid ∧ v.size = count q last ∧
    v.contents = desired q last ∧ To p start (.live (commitCode k) vs mid)

variable {m : Memory} {s : Site} {q : State} {p : Program} {k : Code} {vs stack : Stack}
  {i : Info} {order : List Nat} {n : Nat} {last : Option Item} {b : Budget} {start : Theseus.State}

theorem finish_prefix (link : Header.Linked library p) (h : Ready m s q)
    (prefix' : Prefix p start m s q n (arg last) b k vs)
    (guarded : m.blocks[0]? = some none) (input : Input Tracked.Members m s q last)
    (space : count q last ≤ n) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    Filled p start m s q n last b k vs ∨ Failure p start m s q b k vs (count q last) := by
  obtain ⟨mid,v,paid,steps,eq,a,f,path⟩ := prefix'
  have contents : v.contents = q.contents := by
    rw [f.values,eq,show q.size = q.contents.length by simp [State.size,State.contents,values],
      List.take_length]
  cases last with
  | none =>
    refine .inl ⟨mid,v,paid,⟨a,f.tmp,f.plan,f.legal,?_⟩,steps,eq,?_,
      path.trans (a.skip h guarded f.original.runtime)⟩
    · rw [← eq]; exact f.slot
    · simp [desired,values,contents]
  | some x =>
    by_cases alloc : paid.allocations = 0
    · exact .inr (last_failed (x := x) link h a f guarded input steps (.allocation alloc)
        ordinary safe room path)
    by_cases copies : paid.copies = 0
    · exact .inr (last_failed (x := x) link h a f guarded input steps (.copy alloc copies)
        ordinary safe room path)
    obtain ⟨out,run,done⟩ := last_success (x := x) (vs := vs) link h a f guarded input
      alloc copies eq space ordinary room
    refine .inl ⟨out,v.push (Append.nextItem mid x),_,done,?_,?_,?_,path.trans run⟩
    · rw [State.push_size]
      exact steps.snoc alloc copies
    · rw [State.push_size,eq]; rfl
    · rw [desired,← contents]
      simp [State.push,State.contents,values,Append.nextItem]

theorem fill (link : Header.Linked library p) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (guarded : m.blocks[0]? = some none) (input : Input Tracked.Members m s q last)
    (pos : 0 < n) (le : n ≤ limit) (space : count q last ≤ n)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr (arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    let initial := Theseus.State.live (.invoke i growName order :: k) stack m
    Filled p initial m s q n last b k vs ∨ Failure p initial m s q b k vs (count q last) := by
  rcases attempt (i := i) link h budget legal ok pos le (Nat.le_trans (count_le _ _) space)
    hd ordinary safe room with success|failure
  · exact finish_prefix link h success guarded input space ordinary safe room
  obtain ⟨v,out,paid,final,d,code,lt,rest⟩ := failure
  exact .inr ⟨v,out,paid,final,d,code,Nat.lt_of_lt_of_le lt (count_le _ _),rest⟩

end Theseus.Library.Mini.Grow
