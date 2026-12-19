import Theseus.Library.Mini.RelocateEntry

/-! Closing the two value parameters after the body scope has ended.
The failed table constructor has no registered vector destructor. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {q : State} {b : Budget}
  {n j : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} {ex : ExceptionObject}

theorem leave (intact : Wrapper.Intact m (frame m s n) out) :
    out.actions = [] ∧ out.leave = Wrapper.close m out := by
  have h : Wrapper.Intact m (Reserve.inner m s "d29" n) out.enter.enter :=
    ⟨by simp only [Memory.enter,Reserve.inner,intact.scopes];rfl,intact.kept⟩
  obtain ⟨_,_,endActions,back⟩ := Reserve.leaves h
  exact ⟨endActions,back⟩

theorem finish (intact : Wrapper.Intact m (frame m s n) out) :
    To p (.live (exit k) vs out) (.live k (.unit :: vs) (Wrapper.close m out)) := by
  obtain ⟨actions,back⟩ := leave intact
  rw [← back]
  exact To.step (u := .live (.leave :: k) (.unit :: vs) out) rfl rfl (To.leave actions)

theorem unwind (intact : Wrapper.Intact m (frame m s n) out) :
    To p (.live (.propagate ex :: exit k) vs out)
      (.live (.propagate ex :: k) vs (Wrapper.close m out)) := by
  obtain ⟨actions,back⟩ := leave intact
  rw [← back]
  exact Arguments.propagate rfl actions

theorem failed_table (a : Base m s q b) (n : Nat) :
    let out := (temp m q n).exception
    Grow.RolledBack m out q.plan 9 (m.blocks.size+8) 71 ∧ Ready out s q ∧ PlanAt out q.plan b := by
  let g := temp m q n
  have eq : g.exception.blocks = g.failed.blocks := rfl
  have old (j) (lt : j < m.blocks.size) : g.exception.blocks[j]? = m.blocks[j]? := by
    rw [eq]
    exact Growth.failed_prior lt
  have size : g.exception.blocks.size = m.blocks.size+9 := by
    simp [Growth.exception,Dynamic.install,Method.padded_size,g,temp]
  refine ⟨⟨⟨rfl,size,?_,fun j lt _ => old j lt,?_⟩,by omega,?_⟩,a.ready.extend old a.ready.runtime,
    a.plan.transport (fun j _ => old j) a.ready.runtime⟩
  · intro j dead
    exact (old j (Array.getElem?_eq_some_iff.mp dead).choose).trans dead
  · intro j lo hi ne
    change j < g.exception.blocks.size at hi
    rw [size] at hi
    change g.exception.blocks[j]? = _
    rw [eq]
    exact Growth.failed_hole lo (show j < m.blocks.size+8 by omega)
  · change g.exception.blocks[m.blocks.size+8]? = _
    rw [eq]
    exact g.failed_last

theorem no_table (link : Header.Linked library p) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (denied : b.allocations = 0)
    (gt : q.cap < n) (le : n ≤ limit)
    (hd : gather order stack = ([.ptr s.loc,.num n],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+11 ≤ 2^31) :
    ∃ out, To p (.live (.invoke i reserveMoveName order :: k) stack m)
      (.live (.propagate (Catch.object (m.blocks.size+10)) :: k) vs out) ∧
      Grow.RolledBack m out q.plan 11 (m.blocks.size+10) 71 ∧ Ready out s q ∧ PlanAt out q.plan b := by
  let g := temp (frame m s n) q n
  have f := wrapper (n := n) h
  have a := base (n := n) h budget legal
  have hp : PlanAt g.f.before g.r b := a.plan.enter
  have evals := args (p := p) h n
  have run := Growth.failure (g := g) (k := allocationCode k) (vs := vs)
    (i := Source.info "130:16" ty) link hp
    (by change (frame m s n).blocks.size+9 ≤ _;rw [f.size];omega)
    rfl evals.1 evals.2 (fun _ _ => ordinary _ _) denied (safe _)
  obtain ⟨fail,old,plan⟩ := failed_table a n
  obtain ⟨intact,post,after⟩ := f.rollback h fail old
  have eq : (frame m s n).blocks.size+8 = m.blocks.size+10 := by rw [f.size]
  rw [eq] at post
  refine ⟨_,(enter link h gt le hd ordinary (by omega)).trans (run.trans ?_),post,after,
    Wrapper.close_plan h plan⟩
  rw [← eq]
  exact (Growth.failed_scope (rest := exit k) rfl rfl).trans (unwind intact)

end Theseus.Library.Mini.Relocate
