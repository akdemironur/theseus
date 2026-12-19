import Theseus.Library.Mini.TrackedAPI
import Theseus.Library.Mini.TrackedDelete
import Theseus.Library.Mini.PlanView

noncomputable section
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def concrete : View where
  live x m := ItemLayout m x
  own := item

theorem exchange {γ : GName} {m out : Memory} {q : Plan} {x : Item} {b : Budget}
    (elem : ItemAt m q x) (plan : PlanAt m q b)
    (after : PlanAt out q b.record) (facts : Disposed m out q x) :
    heap γ m ∗ item γ q x ∗ budget γ q b ⊢ |==> (heap γ out ∗ budget γ q b.record) := by
  have cover := (itemBatch.covers elem).append (planBatch.covers plan)
  have step := heap.exchange (γ := γ) cover (planBatch.unique q b.record)
    (fun _ _ => planBatch.valid after)
    (fun _ mem => .inl (.inr (planBatch.member mem)))
    (fun j lt nw => facts.keep j lt (fun h => nw (.inl h)) (fun h => nw (.inr h)))
    after.destroyed.runtime
  unfold item budget
  iintro ⟨W,T,B⟩
  ihave H := (tickets.append _ _).2 $$ [$T $B]
  iapply step $$ [$W $H]

theorem delete_rule {p : Program} (link : Header.Linked library p) :
    Delete p concrete concretePlan := by
  intro m q x b γ e i k vs live valid ok apart space ptr
  have read : heap γ m ∗ item γ q x ∗ budget γ q b ⊢ ⌜ItemAt m q x ∧ PlanAt m q b⌝ := by
    iintro ⟨W,T,B⟩
    ihave %elem := item.read (m := m) (x := x) (phase := .live) live $$ [$W $T]
    ihave %plan := budget.read (m := m) (q := q) valid $$ [$W $B]
    ipureintro
    exact ⟨elem,plan⟩
  refine Rule.inspect read ?_
  rintro ⟨elem,plan⟩
  obtain ⟨out,path,post,scopes,size,temp,gone,keep⟩ :=
    delete (i := i) (k := k) (vs := vs) link elem plan apart ok space ptr
  have facts : Disposed m out q x := ⟨scopes,size,temp,gone,keep⟩
  refine Rule.lift (out := out) (exit := .value .unit)
    (word := [.entered ⟨x.loc,0,trackedDtorName⟩]) path ?_
  have own : concretePlan.own = budget := rfl
  unfold deleted
  rw [own,show concrete.own = item from rfl]
  iintro ⟨W,T,B⟩
  imod exchange elem plan post facts $$ [$W $T $B] with ⟨W,B⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,post.layout,facts⟩

end Theseus.Library.Mini.Tracked
