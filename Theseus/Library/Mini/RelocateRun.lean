import Theseus.Library.Mini.RelocateCommit

/-! Complete the allocating path of reserve_move. Once all placeholder
objects exist the remainder cannot propagate an exception. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def Success (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ out, ∃ w : State, w.size = q.size ∧ w.contents = q.contents ∧ w.cap = n ∧
    Segment p start (.live k (.unit :: vs) out) (releases q.items ++ [(tempSite m).entry]) ∧
    Grow.Completed m out s q w (16+9*q.size) ∧ Ready out s w ∧
    PlanAt out q.plan (counted (pay b (q.size+1)) q.items)

def Failure (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (k : Code) (vs : Stack) :=
  let i := b.allocations.toNat-1
  let j := m.blocks.size+12+6*i
  ∃ out, ∃ u : State, u.size = i ∧ i < q.size ∧ u.contents = List.replicate i 0 ∧
    Segment p start (.live (.propagate (Catch.object j) :: k) vs out)
      ((tempSite m).entry :: releases u.items) ∧
    Grow.RolledBack m out q.plan (15+8*i) j 71 ∧ Ready out s q ∧
    PlanAt out q.plan (counted (pay b (i+1)) u.items) ∧
    ((tempSite m).entry :: releases u.items).Nodup ∧
    (∀ r, u.owns (tempSite m) r → out.blocks[r]? = some none)

variable {p : Program} {m mid : Memory} {s : Site} {q u : State} {b : Budget}
  {n : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} {start : Theseus.State}

theorem complete (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (frame m s n) mid s q u n b) (len : u.size = q.size)
    (entry : To p start (.live (moveCode k) vs mid)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    Success p start m s q n b k vs := by
  have f := wrapper (n := n) h
  have sz := a.size
  rw [len,f.size] at sz
  obtain ⟨out,v,w,z,run⟩ := move (k := publishCode k) (vs := vs) link a len
    (fun _ _ => ordinary _ _) (by omega)
  obtain ⟨last,path,done,next,plan⟩ := z.publish (vs := vs) link ordinary
    (by rw [z.size,f.size];omega)
  obtain ⟨intact,post,after⟩ := f.success h (done.completed z next)
    (next.leaveBlock a.base.ready.runtime)
  rw [site_eq h] at path
  rw [show 2+(14+9*q.size) = 16+9*q.size by omega] at post
  have tail := (done.expire (p := p) (vs := vs) (k := exit k)).trans (finish intact)
  refine ⟨_,w,z.tmp.size.trans len,z.values,z.tmp.cap.trans a.cap,?_,post,after,
    Wrapper.close_plan h (plan.leaveBlock a.base.ready.runtime)⟩
  simpa only [List.nil_append,List.append_nil] using (entry.trans run).trans (path.trans tail)

theorem fail (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (frame m s n) mid s q u n b) (lt : u.size < q.size)
    (len : u.size = b.allocations.toNat-1)
    (entry : To p start (.live (.propagate (Catch.object (mid.blocks.size+1)) ::
        allocAgain :: moveCode k) vs (error mid)))
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    Failure p start m s q b k vs := by
  obtain ⟨out,path,post,old,plan,once,dead⟩ := rollback (k := k) (vs := vs) link h a room
  unfold Failure
  rw [← len]
  exact ⟨out,u,rfl,lt,a.contents,entry.trans path,post,old,plan,once,dead⟩

theorem run (link : Header.Linked library p) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (gt : q.cap < n) (le : n ≤ limit)
    (hd : gather order stack = ([.ptr s.loc,.num n],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    let start := Theseus.State.live (.invoke i reserveMoveName order :: k) stack m
    (Enough b q.size ∧ Success p start m s q n b k vs) ∨
    (¬Enough b q.size ∧ Failure p start m s q b k vs) := by
  obtain ⟨mid,u,a,res⟩ := preallocate (i := i) link h budget legal ok gt le hd ordinary safe (by omega)
  rcases res with ⟨len,yes,path⟩ | ⟨lt,no,len,path⟩
  · exact .inl ⟨yes,complete link h a len path ordinary room⟩
  exact .inr ⟨no,fail link h a lt len path room⟩

end Theseus.Library.Mini.Relocate
