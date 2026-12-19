import Theseus.Applications.Growth.Allocate
import Theseus.Applications.Growth.Unwind

/-! Convert the exact cleanup effect into a preservation and budget statement
over the original vector. All earlier borrows can still be used here. -/
namespace Theseus.Applications.Rebuild
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {m mid out : Memory} {s : Site} {q v : Mini.State} {g : Growth}
  {p : Program} {k : Code} {vs : Stack} {n j d : Nat} {last : Addr} {b : Budget} {code : Int}

abbrev afterScope (g : Growth) (out : Memory) : Memory := ⟨out.blocks,g.f.rest⟩

def Dropped (g : Growth) (mid out : Memory) (s : Site) (q v : Mini.State) (b : Budget) (code : Int) :=
  Scan.Dropped mid out s q g.f.site v (idx g) b code

theorem Frontier.lower (a : Frontier g mid v d) : g.f.bs.size+10 ≤ mid.blocks.size := by
  rw [a.size]; omega

theorem Frontier.scope (a : Frontier g mid v d) (empty : g.f.sc = {}) :
    Scan.ScopeOf mid g.f.site (idx g) :=
  Framework.Retirement.Pair.keep (prepare_scope (b := Budget.initial) empty) a.scopes

theorem Frontier.expire (a : Frontier g mid v d) (empty : g.f.sc = {})
    (scopes : out.scopes = mid.scopes) (dead : out.blocks[idx g]? = some none)
    (gone : out.blocks[g.f.site.root]? = some none) :
    To p (.live (.expire :: k) vs out) (.live k vs (afterScope g out)) := by
  refine Framework.Retirement.expire (scopes.trans a.scopes) ?_
  have ids : (indexed g (idx g)).owned = [idx g,g.f.site.root] := by
    simp [indexed,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,Site.loc,empty]
  rw [ids]
  simpa using And.intro dead gone

theorem Dropped.size (gone : Dropped g mid out s q v b code) :
    out.blocks.size = mid.blocks.size+1+(2*v.size+2) := by
  simp only [gone.effect.size,Scan.cleared,released_size,Scan.raised,install,Array.size_push]

theorem Dropped.earlier (gone : Dropped g mid out s q v b code) (a : Frontier g mid v d)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) : out.blocks[j]? = g.f.bs[j]? := by
  have low := a.lower
  have free : j ≠ idx g := by unfold idx; omega
  have size : (Scan.cleared mid code (idx g)).blocks.size = mid.blocks.size+1 := by
    simp [Scan.cleared,released_size,Scan.raised,install]
  rw [gone.effect.same j (by omega) (a.away lt no),Scan.cleared,released_other _ free]
  have neq : j ≠ mid.blocks.size := by omega
  simp only [Scan.raised,install,Array.getElem?_push,ite_eq_right neq]
  exact a.old j lt no

theorem Dropped.holes (gone : Dropped g mid out s q v b code) (a : Frontier g mid v d)
    (lo : g.f.bs.size ≤ j) (hi : j < out.blocks.size) (ne : mid.blocks.size ≠ j) :
    out.blocks[j]? = some none := by
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · by_cases eq : j = idx g
    · rw [eq]; exact gone.indexDead
    by_cases member : v.owns g.f.site j
    · exact gone.effect.freed _ member
    apply gone.effect.dead
    rw [Scan.cleared,released_other _ eq]
    simp only [Scan.raised,install,Array.getElem?_push,ite_eq_right (Ne.symm ne)]
    exact a.holes _ lo lt eq member
  · apply gone.effect.holes _ _ hi
    simp only [Scan.cleared,released_size,Scan.raised,install,Array.size_push]
    omega

theorem Dropped.returning (gone : Dropped (temp m s q n last) mid out s q v b code)
    (a : Frontier (temp m s q n last) mid v d) (h : Ready m s q) :
    Returning m s n last (afterScope (temp m s q n last) out) :=
  Rebuild.returning h.runtime rfl (fun _ lo hi => gone.earlier a (by rw [temp_size]; exact hi)
    (fun hit => Nat.not_lt_of_ge lo (h.present (.inr hit))))

theorem Dropped.exit (gone : Dropped (temp m s q n last) mid out s q v b code)
    (a : Frontier (temp m s q n last) mid v d) (h : Ready m s q) :
    let ex := Catch.object mid.blocks.size
    To p (.live (.expire :: .propagate ex :: .endCall growName .void :: k) vs out)
      (.live (.propagate ex :: k) vs (close m (afterScope (temp m s q n last) out))) := by
  have root := gone.effect.freed (temp m s q n last).f.site.root (.inl (by simp [Site.owns]))
  exact (a.expire rfl gone.effect.scopes gone.indexDead root).trans (gone.returning a h).unwind

variable {m mid out : Memory} {s : Site} {q v : Mini.State}
  {p : Program} {k rest : Code} {vs : Stack} {n j d : Nat} {last : Addr} {b : Budget} {code : Int}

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
    (f : Scan.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) b)
    (room : mid.blocks.size+1+2*v.size+2 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k)) (code : Int) :
    let ex := Catch.object mid.blocks.size
    let events := (temp m s q n last).f.site.entry :: releases v.items
    ∃ out, Segment p (.live (.propagate ex :: rest) vs (Scan.raised mid code))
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

def Failure (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : Mini.State)
    (b : Budget) (k : Code) (vs : Stack) (count : Nat) :=
  ∃ (v : Mini.State) (out : Memory) (paid final : Budget) (d : Nat) (code : Int),
    v.size < count ∧ v.contents = q.contents.take v.size ∧
    Copy.Passed (b.spend .allocation) v.size paid ∧ Copy.Refused paid d code final ∧
    Segment p start (.live (.propagate (Catch.object (m.blocks.size+13+7*v.size+d)) :: k) vs out)
      (events m v.items) ∧
    RolledBack m out q.plan (16+9*v.size+d) (m.blocks.size+13+7*v.size+d) code ∧
    Ready out s q ∧ PlanAt out q.plan (counted final v.items) ∧ (events m v.items).Nodup ∧
    (∀ j, v.owns ⟨Syntax.tmp.1.id,m.blocks.size+3⟩ j → out.blocks[j]? = some none)

variable {m mid : Memory} {s : Site} {q v : Mini.State}
  {p : Program} {k rest : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  {n j d count : Nat} {last : Addr} {b c paid : Budget} {code : Int} {start : Theseus.State}

theorem fail (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n last) mid v d)
    (f : Scan.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) c)
    (charged : Copy.Passed (b.spend .allocation) v.size paid)
    (stop : Copy.Refused paid d code c) (strict : v.size < count)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k))
    (run : To p start (.live (.propagate (Catch.object mid.blocks.size) :: rest) vs
      (Scan.raised mid code))) : Failure p start m s q b k vs count := by
  have sz : mid.blocks.size = m.blocks.size+13+7*v.size+d := by
    rw [a.size,temp_size]
  have max : d ≤ 7 := by cases stop <;> decide
  have bound := f.bound
  obtain ⟨out,path,post,old,plan,unique,freed⟩ := unwind (vs := vs) link h a f (by omega) target code
  have name : (temp m s q n last).f.site = ⟨Syntax.tmp.1.id,m.blocks.size+3⟩ := by
    simp [temp,Fresh.site]
  have whole := run.trans path
  rw [name,sz] at whole
  rw [name] at unique freed
  rw [sz] at post
  exact ⟨v,out,paid,c,d,code,strict,f.values,charged,stop,whole,post,old,plan,unique,freed⟩

def Prefix (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : Mini.State)
    (n : Nat) (last : Addr) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  let g := temp m s q n last
  ∃ mid v c, Copy.Passed (b.spend .allocation) v.size c ∧
    v.size = q.size ∧ Frontier g mid v 0 ∧
    Scan.Frame mid s q g.f.site v (idx g) c ∧ To p start (.live (tail k) vs mid)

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
  · have size : v.size = number := by simpa [Growth.state,Mini.State.size] using change.size
    rw [← size] at steps
    exact .inl ⟨mid,v,c,steps,done,Frontier.of_progress hp pos change rfl,change.frame,path⟩
  · have size : v.size = number := by simpa [Growth.state,Mini.State.size] using change.size
    rw [← size] at steps
    exact .inr (fail link h (Frontier.of_progress hp pos change rfl) change.frame steps stop
      lt room rfl path)

end Theseus.Applications.Rebuild
