import Theseus.Library.Mini.LocalOwnership
import Theseus.Library.Mini.LocalPlan
import Theseus.Library.Mini.LocalDestroy
import Theseus.Library.Mini.Sharing

/-! Link the automatic plan and borrowed sources to the public
declaration rules. No caller is fixed by these proofs. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program}

theorem planDeclaration (link : Header.Linked library p) : PlanDeclaration p concretePlan := by
  intro γ f i k vs type nz rt space
  obtain ⟨out,path,plan,h⟩ := LocalPlan.construct (f := f) link nz rt space i type
  refine Rule.lift (exit := .fall) (out := out) (path k vs) ?_
  rw [show concretePlan.own = budget from rfl]
  iintro ⟨W,-⟩
  imod h.issuePlan plan $$ W with ⟨W,B⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h,plan.layout⟩

theorem localDeclaration (link : Header.Linked library p) :
    LocalDeclaration p localView concretePlan := by
  intro γ f r b i j l n k vs type int fits live name ne space
  rw [show concretePlan.own = budget from rfl]
  refine Rule.inspect (budget.read (b := b) (m := f.before) (q := r) live) ?_
  intro plan
  obtain ⟨out,path,item,h⟩ := LocalTracked.construct link plan name ne space i j l type int n fits
  have after : PlanAt out r b :=
    plan.transport (fun a _ lt => h.other a lt) h.runtime
  refine Rule.lift (exit := .fall) (out := out) (path k vs) ?_
  iintro ⟨W,B⟩
  imod h.issueItem item $$ W with ⟨W,T⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h,after.layout,item⟩

theorem localDestructor (link : Header.Linked library p) :
    LocalDestructor p localView concretePlan := by
  intro γ m r b x id k vs item live apart legal room
  change LocalItem m r x id at item
  rw [show concretePlan.own = budget from rfl]
  have read : heap γ m ∗ budget γ r b ∗ localView.own γ r x ⊢ ⌜PlanAt m r b⌝ := by
    iintro ⟨W,B,-⟩
    iapply budget.read (m := m) (q := r) live $$ [$W $B]
  refine Rule.inspect read ?_
  intro plan
  obtain ⟨out,path,after,scopes,size,tail,dead,same⟩ :=
    LocalTracked.destroy (k := k) (vs := vs) link item plan apart legal room
  refine Rule.lift (exit := .fall) (out := out) path ?_
  iintro H
  imod item.retire plan after same $$ H with ⟨W,B⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,after.layout,scopes,size,tail,dead,same⟩

theorem locals (link : Header.Linked library p) : Locals p concrete localView concretePlan where
  plan := planDeclaration link
  source := localDeclaration link
  destroy := localDestructor link
  planActive live := ⟨_,live.direct.present,rfl⟩
  vectorActive live := ⟨_,live.vector.direct.present,rfl⟩

end Theseus.Library.Mini
