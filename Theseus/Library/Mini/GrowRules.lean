import Theseus.Library.Mini.GrowExchange

/-! Caller-facing growth rules. The budget selects the branch. The
framed caller receives either the new representation or the entire old
one and rights to the propagated exception. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {start : Theseus.State} {m out : Memory} {s : Site} {q v : State}
  {b paid final : Budget} {offset n d : Nat} {code : Int} {last : Option Item}
  {k : Code} {vs : Stack} {γ : GName}

theorem table_rule (h : Ready m s q) (plan : PlanAt m q.plan b) (zero : b.allocations = 0)
    (path : To p start (.live (.propagate (Catch.object (m.blocks.size+offset+11)) :: k) vs out))
    (step : RolledBack m out q.plan (offset+12) (m.blocks.size+offset+11) 71)
    (old : Ready out s q) (same : PlanAt out q.plan b) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b)
      k vs (post concrete concretePlan γ m s q b n last offset) := by
  rw [post,ite_eq_left zero]
  refine Rule.lift (out := out) (exit := .raised (Catch.object (m.blocks.size+offset+11)))
    (word := []) path ?_
  dsimp only [refusedTable]
  iintro H
  imod step.update h plan same $$ H with ⟨W,P,E⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,step,old.layout,same.layout⟩

theorem normal_rule (h : Ready m s q) (plan : PlanAt m q.plan b) (ok : b.allocations ≠ 0)
    (steps : Copy.Passed (b.spend .allocation) v.size paid)
    (len : v.size = count q last) (values : v.contents = desired q last) (cap : v.cap = n)
    (path : Segment p start (.live k (.unit :: vs) out)
      (completedEvents (Method.padded m offset) q.items))
    (step : Completed m out s q v (offset+(17+7*v.size+2*q.size)))
    (next : Ready out s v) (charge : PlanAt out q.plan (counted paid q.items)) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b)
      k vs (post concrete concretePlan γ m s q b n last offset) := by
  have yes := enough steps
  rw [len] at yes
  rw [post,ite_eq_right ok,ite_eq_left yes]
  refine Rule.lift (out := out) (exit := .value .unit) path ?_
  unfold completed
  iintro H
  imod step.update h plan next charge $$ H with ⟨W,P⟩
  imodintro
  iframe W
  iexists v
  iexists paid
  iframe
  ipureintro
  exact ⟨rfl,rfl,completed_once _ h.layout.legal.separate,steps,len,values,cap,step,
    next.layout,next.layout.plan⟩

theorem failure_rule (h : Ready m s q) (plan : PlanAt m q.plan b) (ok : b.allocations ≠ 0)
    (lt : v.size < count q last) (contents : v.contents = q.contents.take v.size)
    (steps : Copy.Passed (b.spend .allocation) v.size paid) (stop : Copy.Refused paid d code final)
    (path : Segment p start
      (.live (.propagate (Catch.object (m.blocks.size+offset+13+7*v.size+d)) :: k) vs out)
      (events (Method.padded m offset) v.items))
    (step : RolledBack m out q.plan (offset+(16+9*v.size+d)) (m.blocks.size+offset+13+7*v.size+d) code)
    (old : Ready out s q) (charge : PlanAt out q.plan (counted final v.items))
    (once : (events (Method.padded m offset) v.items).Nodup)
    (dead : ∀ j, v.owns ⟨"d19",m.blocks.size+offset+3⟩ j → out.blocks[j]? = some none) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b)
      k vs (post concrete concretePlan γ m s q b n last offset) := by
  rw [post,ite_eq_right ok,ite_eq_right (insufficient steps stop lt)]
  refine Rule.lift (out := out)
    (exit := .raised (Catch.object (m.blocks.size+offset+13+7*v.size+d))) path ?_
  unfold refusedCopy
  iintro H
  imod step.update h plan charge $$ H with ⟨W,P,E⟩
  imodintro
  iframe W
  iexists (⟨v,paid,final,d,code⟩ : Refusal)
  dsimp only [Refusal.budget,Refusal.site]
  iframe
  ipureintro
  exact ⟨rfl,rfl,once,lt,contents,steps,stop,step,dead,old.layout,charge.layout⟩

theorem implementation (link : Header.Linked library p) :
    Spec p concrete concretePlan Tracked.Members := by
  intro γ m s q b n last k vs live valid legal guarded input pos le space ordinary safe room
    i order stack hd
  refine Rule.inspect (usingPlan.read (m := m) (s := s) (q := q) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  rcases run (i := i) link h plan legal guarded input pos le space hd ordinary safe room with
    ⟨zero,out,path,step,old,same⟩|⟨ok,success|failure⟩
  · exact table_rule h plan zero path step old same
  · obtain ⟨v,out,paid,steps,len,vals,cap,path,step,next,charge,_⟩ := success
    exact normal_rule h plan ok steps len vals cap path (by rw [Nat.zero_add]; exact step) next charge
  · obtain ⟨v,out,paid,final,d,code,lt,values,steps,stop,path,step,old,charge,once,dead⟩ := failure
    exact failure_rule h plan ok lt values steps stop path (by rw [Nat.zero_add]; exact step) old charge once dead

end Theseus.Library.Mini.Grow
