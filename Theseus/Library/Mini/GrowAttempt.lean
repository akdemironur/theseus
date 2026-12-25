import Theseus.Library.Mini.GrowUnwind
import Theseus.Library.Mini.GrowModel

/-! Roll the copy failure all the way back to the caller. The original
blocks and item identities survive. The plan carries exactly the charges
and destructor records for the completed prefix. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {m mid out : Memory} {s : Site} {q v : State} {p : Program} {k rest : Code}
  {vs stack : Stack} {i : Info} {order : List Nat} {n j d count : Nat} {last : Addr}
  {b c paid : Budget} {code : Int} {start : Theseus.State}

theorem refused_rollback (h : Ready m s q) (budget : PlanAt m q.plan b) (n : Nat) (last : Addr) :
    RolledBack m (refused m s q n last) q.plan 12 (m.blocks.size+11) 71 ∧
    Ready (refused m s q n last) s q ∧ PlanAt (refused m s q n last) q.plan b := by
  obtain ⟨sc,sz,error,holes,old,post,plan⟩ := refused_post h budget n last
  refine ⟨⟨⟨sc,sz,?_,fun j lt _ => old j lt,?_⟩,by omega,error⟩,post,plan⟩
  · exact fun j dead => (old j (Array.getElem?_eq_some_iff.mp dead).choose).trans dead
  · intro j lo hi ne
    exact holes j lo (by omega)

theorem Dropped.rollback (gone : Dropped (temp m s q n last) mid out s q v b code)
    (a : Frontier (temp m s q n last) mid v d) (h : Ready m s q) :
    let final := close m (afterScope (temp m s q n last) out)
    RolledBack m final q.plan (16+9*v.size+d) mid.blocks.size code ∧
    Ready final s q ∧ PlanAt final q.plan (counted b v.items) := by
  intro final
  have sz := a.size
  rw [temp_size] at sz
  have ret := gone.returning a h
  have cost : final.blocks.size = m.blocks.size+(16+9*v.size+d) := by
    rw [show final.blocks.size = out.blocks.size from close_size,gone.size]
    omega
  have same (j : Nat) (lt : j < m.blocks.size) (no : ¬q.plan.owns j) :
      final.blocks[j]? = m.blocks[j]? :=
    close_kept (s := s) (n := n) (last := last) lt
      (gone.earlier a (by rw [temp_size]; omega) no)
  have charged : PlanAt final q.plan (counted b v.items) :=
    close_plan (gone.budget.leaveBlock (m := frame m s n last) (runtime h.runtime)) h.runtime
      (fun _ lo _ hit => Nat.not_lt_of_ge lo (h.present (.inr hit)))
  have old := h.replan charged.layout (fun _ hit lt => same _ lt (h.layout.external _ hit))
  refine ⟨⟨⟨rfl,cost,?_,same,?_⟩,by omega,?_⟩,old,charged⟩
  · intro j dead
    exact (same j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun pl => (h.occupied (.inr pl)).live dead)).trans dead
  · intro j lo hi ne
    rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
    · exact ret.dead lo lt
    exact ret.preserves (gone.holes a (by rw [temp_size]; exact ge)
      (by rwa [show final.blocks.size = out.blocks.size from close_size] at hi) ne)
  · exact (close_other (j := mid.blocks.size) (.inr (by omega))).trans gone.exception

theorem unwind (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n last) mid v d)
    (f : Copy.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) b)
    (room : mid.blocks.size+1+2*v.size+2 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k)) (code : Int) :
    let ex := Catch.object mid.blocks.size
    let events := (temp m s q n last).f.site.entry :: releases v.items
    ∃ out, Segment p (.live (.propagate ex :: rest) vs (Copy.raised mid code))
        (.live (.propagate ex :: k) vs out) events ∧
      RolledBack m out q.plan (16+9*v.size+d) mid.blocks.size code ∧
      Ready out s q ∧ PlanAt out q.plan (counted b v.items) ∧ events.Nodup ∧
      (∀ j, v.owns (temp m s q n last).f.site j → out.blocks[j]? = some none) := by
  obtain ⟨out,run,gone⟩ := f.unwindFrom (vs := vs) link room target (a.scope rfl) code
  change Dropped (temp m s q n last) mid out s q v b code at gone
  obtain ⟨post,old,budget⟩ := gone.rollback a h
  have finish := gone.exit (p := p) (k := k) (vs := vs) a h
  exact ⟨_,by simpa using run.trans finish,post,old,budget,gone.once,
    fun j hit => (gone.returning a h).preserves (gone.effect.freed j hit)⟩

/-! The first refused charge fixes the failure code and the identity
of every completed object that will be destroyed. There can be no
unreported surviving allocation or repeated destructor event. -/
def Failure (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (k : Code) (vs : Stack) (count : Nat) :=
  ∃ (v : State) (out : Memory) (paid final : Budget) (d : Nat) (code : Int),
    v.size < count ∧ v.contents = q.contents.take v.size ∧
    Copy.Passed (b.spend .allocation) v.size paid ∧ Copy.Refused paid d code final ∧
    Segment p start (.live (.propagate (Catch.object (m.blocks.size+13+7*v.size+d)) :: k) vs out)
      (events m v.items) ∧
    RolledBack m out q.plan (16+9*v.size+d) (m.blocks.size+13+7*v.size+d) code ∧
    Ready out s q ∧ PlanAt out q.plan (counted final v.items) ∧ (events m v.items).Nodup ∧
    (∀ j, v.owns ⟨"d19",m.blocks.size+3⟩ j → out.blocks[j]? = some none)

theorem fail (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n last) mid v d)
    (f : Copy.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) c)
    (charged : Copy.Passed (b.spend .allocation) v.size paid)
    (stop : Copy.Refused paid d code c) (strict : v.size < count)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k))
    (run : To p start (.live (.propagate (Catch.object mid.blocks.size) :: rest) vs
      (Copy.raised mid code))) : Failure p start m s q b k vs count := by
  have sz : mid.blocks.size = m.blocks.size+13+7*v.size+d := by
    rw [a.size,temp_size]
  have max : d ≤ 7 := by cases stop <;> decide
  have bound := f.bound
  obtain ⟨out,path,post,old,plan,unique,freed⟩ := unwind (vs := vs) link h a f (by omega) target code
  have name : (temp m s q n last).f.site = ⟨"d19",m.blocks.size+3⟩ := by
    simp [temp,Fresh.site]
  have whole := run.trans path
  rw [name,sz] at whole
  rw [name] at unique freed
  rw [sz] at post
  exact ⟨v,out,paid,c,d,code,strict,f.values,charged,stop,whole,post,old,plan,unique,freed⟩

def Prefix (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Addr) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  let g := temp m s q n last
  ∃ mid v c, Copy.Passed (b.spend .allocation) v.size c ∧
    v.size = q.size ∧ Frontier g mid v 0 ∧
    Copy.Frame mid s q g.f.site v (idx g) c ∧ To p start (.live (tail k) vs mid)

theorem attempt (link : Header.Linked library p) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (pos : 0 < n) (le : n ≤ limit) (space : q.size ≤ n)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    let initial := Theseus.State.live (.invoke i growName order :: k) stack m
    Prefix p initial m s q n last b k vs ∨ Failure p initial m s q b k vs q.size := by
  obtain ⟨mid,v,number,c,steps,final⟩ :=
    copy_prefix (i := i) link h budget legal ok pos le space hd ordinary safe (by omega)
  have hp := temp_plan (s := s) (q := q) (n := n) (last := last) budget
  rcases final with ⟨done,change,path⟩|⟨lt,d,code,final,stop,change,path⟩
  · have size : v.size = number := by simpa [Growth.state,State.size] using change.size
    rw [← size] at steps
    exact .inl ⟨mid,v,c,steps,done,Frontier.of_progress hp pos change rfl,change.frame,path⟩
  · have size : v.size = number := by simpa [Growth.state,State.size] using change.size
    rw [← size] at steps
    exact .inr (fail link h (Frontier.of_progress hp pos change rfl) change.frame steps stop
      lt room rfl path)

end Theseus.Library.Mini.Grow
