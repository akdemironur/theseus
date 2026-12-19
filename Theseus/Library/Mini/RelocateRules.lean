import Theseus.Library.Mini.RelocateRun

/-! The observable branch depends only on the signed request, the old
state and the allocation counter. Return the vector, the charged plan
and exactly the exception rights needed for a handler. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {s : Site} {q : State} {b : Budget}
  {n : Nat} {k : Code} {vs : Stack} {start : Theseus.State} {γ : GName}

theorem table_rule (h : Ready m s q) (plan : PlanAt m q.plan b)
    (path : To p start (.live (.propagate (Catch.object (m.blocks.size+10)) :: k) vs out))
    (step : Grow.RolledBack m out q.plan 11 (m.blocks.size+10) 71)
    (old : Ready out s q) (same : PlanAt out q.plan b) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b)
      k vs (rejected concrete concretePlan γ m s q b 10 71) := by
  refine Rule.lift (out := out) (exit := .raised (Catch.object (m.blocks.size+10)))
    (word := []) path ?_
  dsimp only [rejected]
  iintro H
  imod step.update h plan same $$ H with ⟨W,P,E⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,step,old.layout,same.layout⟩

theorem Success.rule (h : Ready m s q) (plan : PlanAt m q.plan b)
    (run : Success p start m s q n b k vs) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b)
      k vs (completed concrete concretePlan γ m s q b n) := by
  obtain ⟨out,v,len,values,cap,path,step,next,charge⟩ := run
  have once : (releases q.items ++ [(tempSite m).entry]).Nodup := by
    have pair := List.nodup_cons.mp ((tempSite m).entries_once h.layout.legal.separate)
    refine List.nodup_append.mpr ⟨pair.2,by simp,?_⟩
    rintro a ha c hc rfl
    exact pair.1 ((List.mem_singleton.mp hc) ▸ ha)
  refine Rule.lift (out := out) (exit := .value .unit) path ?_
  unfold completed
  iintro H
  imod step.update h plan next charge $$ H with ⟨W,P⟩
  imodintro
  iframe W
  iexists v
  iframe
  ipureintro
  exact ⟨rfl,rfl,once,len,values,cap,step,next.layout,next.layout.plan⟩

theorem Failure.rule (h : Ready m s q) (plan : PlanAt m q.plan b)
    (run : Failure p start m s q b k vs) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b)
      k vs (failed concrete concretePlan γ m s q b) := by
  obtain ⟨out,u,len,lt,values,path,step,old,charge,once,dead⟩ := run
  refine Rule.lift (out := out)
    (exit := .raised (Catch.object (m.blocks.size+12+6*(b.allocations.toNat-1)))) path ?_
  unfold failed
  iintro H
  imod step.update h plan charge $$ H with ⟨W,P,E⟩
  imodintro
  iframe W
  iexists u
  iframe
  ipureintro
  exact ⟨rfl,rfl,once,len,lt,values,step,dead,old.layout,charge.layout⟩

theorem implementation (link : Header.Linked library p) : Spec p concrete concretePlan := by
  intro γ m s q b n k vs live valid legal _ _ ordinary safe room i order stack hd
  refine Rule.inspect (usingPlan.read (m := m) (s := s) (q := q) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  unfold post
  split
  · exact Reserve.excessive link true h plan (by omega) hd ordinary safe (by omega)
  split
  · exact Reserve.short link true h plan (by omega) hd ordinary (by omega)
  have gt : q.cap < n.toNat := by omega
  have le : n.toNat ≤ limit := by omega
  have actual : gather order stack = ([.ptr s.loc,.num n.toNat],vs) := by
    rwa [Int.toNat_of_nonneg (by omega)]
  split
  · rename_i denied
    obtain ⟨out,path,step,old,same⟩ :=
      no_table (i := i) link h plan legal denied gt le actual ordinary safe (by omega)
    exact table_rule h plan path step old same
  · rename_i ok
    rcases run (i := i) link h plan legal ok gt le actual ordinary safe room with
      ⟨yes,success⟩ | ⟨no,stopped⟩
    · rw [ite_eq_left yes]
      exact success.rule h plan
    · rw [ite_eq_right no]
      exact stopped.rule h plan

end Theseus.Library.Mini.Relocate
