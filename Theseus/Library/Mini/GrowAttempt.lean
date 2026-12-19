import Theseus.Library.Mini.GrowRollback

/-! The first refused charge fixes the failure code and the identity
of every completed object that will be destroyed. There can be no
unreported surviving allocation or repeated destructor event. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def events (m : Memory) (xs : List Item) :=
  Site.entry ⟨"d19",m.blocks.size+3⟩ :: releases xs

def Failure (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (k : Code) (vs : Stack) (count : Nat) :=
  ∃ (v : State) (out : Memory) (paid final : Budget) (d : Nat) (code : Int),
    v.size < count ∧ v.contents = q.contents.take v.size ∧
    Copy.Passed (b.spend .allocation) v.size paid ∧ Copy.Refused paid d code final ∧
    Segment p start (.live (.propagate (Catch.object (m.blocks.size+13+7*v.size+d)) :: k) vs out)
      (events m v.items) ∧
    RolledBack m out q.plan (16+9*v.size+d) (m.blocks.size+13+7*v.size+d) code ∧
    Ready out s q ∧ PlanAt out q.plan (counted final v.items) ∧ (events m v.items).Nodup

variable {m mid : Memory} {s : Site} {q v : State}
  {p : Program} {k rest : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  {n j d count : Nat} {last : Addr} {b c paid : Budget} {code : Int} {start : Theseus.State}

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
  obtain ⟨out,path,post,old,plan,unique⟩ := unwind (vs := vs) link h a f (by omega) target code
  have name : (temp m s q n last).f.site = ⟨"d19",m.blocks.size+3⟩ := by
    simp [temp,Fresh.site]
  have whole := run.trans path
  rw [name,sz] at whole
  rw [name] at unique
  rw [sz] at post
  exact ⟨v,out,paid,c,d,code,strict,f.values,charged,stop,whole,post,old,plan,unique⟩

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
