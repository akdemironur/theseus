import Theseus.Library.Mini.GrowConsequences

/-! Caller-facing growth rules. The budget selects the branch. The
framed caller receives either the new representation or the entire old
one and rights to the propagated exception. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {start : Theseus.State} {m out : Memory} {s : Site} {q v : State}
  {b paid final : Budget} {offset n d : Nat} {code : Int} {last : Option Item}
  {k : Code} {vs : Stack} {γ : GName}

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
