import Theseus.Applications.Growth.Settlement

/-! Discharge the original open indexed contract. Table refusal, publication
and prefix rollback each consume their own path and representation update. -/
namespace Theseus.Applications.Rebuild
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem implementation {p : Program} (link : Header.Linked library p) :
    Grow.Spec p concrete concretePlan Tracked.Members := by
  intro γ m s q b n last k vs live valid legal reserved input pos bound cap ordinary safe room
    i order stack actual
  refine Rule.inspect (usingPlan.read (m:=m) (s:=s) (q:=q) (b:=b) live valid) ?_
  rintro ⟨old,credits⟩
  by_cases zero : b.allocations = 0
  · have abort := no_table (i:=i) link old credits zero actual ordinary safe (by omega)
    obtain ⟨restored,current,same⟩ := refused_rollback old credits n (arg last)
    cpp_settle abort yielding (tableRefund γ m s q b) at Syntax.create
    · exact refund restored old credits same
    rw [post,ite_eq_left zero]
    dsimp only [refusedTable,tableRefund]
    iintro H
    iframe
    ipureintro
    exact ⟨rfl,rfl,restored,current.layout,same.layout⟩
  rcases fill (i:=i) link old credits legal zero reserved input pos bound cap actual ordinary safe
      (by omega) with built | rolled
  · obtain ⟨mid,v,paid,ready,steps,len,values,front⟩ := built
    have size := ready.frontier.size
    rw [temp_size] at size
    have max := count_max q last
    obtain ⟨out,move,change,after,charge⟩ :=
      commit (vs:=vs) link old ready ordinary (by omega)
    have path := front.trans move
    rw [List.nil_append,temporary_site] at path
    cpp_settle path using (publish_storage change old credits after charge) at Syntax.move
    have ok := enough steps
    rw [len] at ok
    rw [post,ite_eq_right zero,ite_eq_left ok]
    unfold completed
    iintro H
    iexists v,paid
    iframe
    ipureintro
    rw [Nat.zero_add]
    exact ⟨rfl,rfl,completed_once m old.layout.legal.separate,steps,len,values,
      ready.frontier.cap,change,after.layout,after.layout.plan⟩
  · obtain ⟨v,out,paid,final,d,code,lt,values,steps,halt,path,change,after,charge,once,dead⟩ := rolled
    by_cases prefixFailure : v.size < q.size
    case' pos => cpp_settle path using (refund change old credits charge) at Syntax.loop
    case' neg => cpp_settle path using (refund change old credits charge) at Syntax.takeLast
    all_goals
      rw [post,ite_eq_right zero,ite_eq_right (insufficient steps halt lt)]
      unfold refusedCopy
      iintro H
      iexists (⟨v,paid,final,d,code⟩ : Refusal)
      dsimp only [Refusal.budget,Refusal.site]
      iframe
      ipureintro
      rw [Nat.zero_add]
      exact ⟨rfl,rfl,once,lt,values,steps,halt,change,dead,after.layout,charge.layout⟩

end Theseus.Applications.Rebuild
