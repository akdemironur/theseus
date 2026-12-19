import Theseus.Library.Mini.GrowPost

/-! All paths through the linked copy_and_grow function from invocation
to the caller. The exception paths preserve the old representation. The
normal path invalidates old borrows and returns fresh, readable storage. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def TableFailure (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (k : Code) (vs : Stack) :=
  ∃ out, To p start (.live (.propagate (Catch.object (m.blocks.size+11)) :: k) vs out) ∧
    RolledBack m out q.plan 12 (m.blocks.size+11) 71 ∧ Ready out s q ∧ PlanAt out q.plan b

def Success (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Option Item) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ (v : State) (out : Memory) (paid : Budget), Copy.Passed (b.spend .allocation) v.size paid ∧
    v.size = count q last ∧ v.contents = desired q last ∧ v.cap = n ∧
    Segment p start (.live k (.unit :: vs) out) (completedEvents m q.items) ∧
    Completed m out s q v (17+7*v.size+2*q.size) ∧
    Ready out s v ∧ PlanAt out q.plan (counted paid q.items) ∧ (completedEvents m q.items).Nodup

def Result (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Option Item) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  b.allocations = 0 ∧ TableFailure p start m s q b k vs ∨
  b.allocations ≠ 0 ∧ (Success p start m s q n last b k vs ∨
    Failure p start m s q b k vs (count q last))

variable {p : Program} {m : Memory} {s : Site} {q : State} {n : Nat}
  {last : Option Item} {b : Budget} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  {start : Theseus.State}

theorem Filled.commit (built : Filled p start m s q n last b k vs)
    (link : Header.Linked library p) (h : Ready m s q) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31) :
    Success p start m s q n last b k vs := by
  obtain ⟨mid,v,paid,f,steps,len,contents,path⟩ := built
  have size := f.frontier.size
  rw [temp_size] at size
  have bound := count_max q last
  obtain ⟨out,run,post,current,plan⟩ :=
    Grow.commit (vs := vs) link h f ordinary (by omega)
  have name : (temp m s q n (arg last)).f.site = ⟨"d19",m.blocks.size+3⟩ := by
    simp [temp,Fresh.site]
  rw [name] at run
  exact ⟨v,out,paid,steps,len,contents,f.frontier.cap,path.trans run,post,current,plan,
    completed_once _ h.layout.legal.separate⟩

theorem run (link : Header.Linked library p) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (guarded : m.blocks[0]? = some none)
    (input : Input Tracked.Members m s q last) (pos : 0 < n) (le : n ≤ limit)
    (space : count q last ≤ n) (hd : gather order stack = ([.ptr s.loc,.num n,.ptr (arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31) :
    Result p (.live (.invoke i growName order :: k) stack m) m s q n last b k vs := by
  by_cases zero : b.allocations = 0
  · exact .inl ⟨zero,_,no_table link h budget zero hd ordinary safe (by omega),
      refused_rollback h budget n (arg last)⟩
  refine .inr ⟨zero,?_⟩
  rcases fill (i := i) link h budget legal zero guarded input pos le space hd ordinary safe
    (by omega) with built|failed
  · exact .inl (built.commit link h ordinary room)
  · exact .inr failed

end Theseus.Library.Mini.Grow
