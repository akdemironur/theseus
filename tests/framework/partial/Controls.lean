import tests.framework.partial.Witness

/-! Two genuine, consecutive transitions each spend two slots. The
    common numeric increment cannot identify their ownership proof. -/
noncomputable section
namespace Theseus.Tests.JointPartial.Witness
open Framework Logic Logic.Indexed Library Library.IntList
open JointDrain (Mark first remove)
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Here := Mark (populated 7)
def before : Here := first (populated 7) input
def afterX : Here := ⟨remove receiver before.state x [y,z],[y,z],2⟩
def afterY : Here := ⟨remove receiver afterX.state y [z],[z],4⟩
def D (γ : GName) := model γ (populated 7) receiver input ref 7
def StepAt (γ : GName) (a b : Here) :=
  (D γ).Joint γ site a ((D γ).store a) ((D γ).tested a) b ((D γ).store b)

theorem firstJoint (γ : GName) : StepAt γ before afterX := by
  have h := filled 7
  have init : (D γ).Live before := start h.ready h.guard h.outside h.keySlot h.room
  have lo : (D γ).Laws γ site := laws
  apply lo.advance
  exact ⟨⟨init,rfl,rfl⟩,.step (g := 1) (b := 1) rfl,rfl⟩

theorem secondJoint (γ : GName) : StepAt γ afterX afterY := by
  have lo : (D γ).Laws γ site := laws
  apply lo.advance
  exact ⟨⟨(firstJoint γ).remaining,rfl,rfl⟩,.step (g := 1) (b := 1) rfl,rfl⟩

theorem paidStop (γ : GName) :
    (D γ).Stop γ site afterY ((D γ).store afterY) ((D γ).tested afterY) ∧
    (D γ).plan.rank afterY = 1 ∧
    ((D γ).tested afterY).blocks.size = ((D γ).store afterY).blocks.size + 1 := by
  have lo : (D γ).Laws γ site := laws
  have last := lo.stop (z := afterY) (v := (D γ).tested afterY)
    ⟨(secondJoint γ).remaining,rfl,rfl⟩
  exact ⟨last,rfl,last.paid⟩

/-- Both matched applications succeed. Crossing only the ownership
    field fails at the constructor of the joint proof. -/
theorem matched (γ : GName) : StepAt γ before afterX ∧ StepAt γ afterX afterY := by
  have p := firstJoint γ
  have q := secondJoint γ
  constructor
  · fail_if_success exact ⟨p.charge,q.ownership,p.guard,p.body,p.remaining,p.descent,p.stable⟩
    exact ⟨p.charge,p.ownership,p.guard,p.body,p.remaining,p.descent,p.stable⟩
  · fail_if_success exact ⟨q.charge,p.ownership,q.guard,q.body,q.remaining,q.descent,q.stable⟩
    exact ⟨q.charge,q.ownership,q.guard,q.body,q.remaining,q.descent,q.stable⟩

theorem incompatible (γ : GName) :
    ((D γ).store afterX).blocks.size = ((D γ).store before).blocks.size + 2 ∧
    ((D γ).store afterY).blocks.size = ((D γ).store afterX).blocks.size + 2 ∧
    ¬(D γ).Ownership γ before ((D γ).store before) ((D γ).tested before) afterY
      ((D γ).store afterY) := by
  refine ⟨by rw [JointLoop.Model.storeSize,JointLoop.Model.storeSize]; rfl,
    by rw [JointLoop.Model.storeSize,JointLoop.Model.storeSize]; rfl,?_⟩
  intro bad
  have move : (D γ).Move before afterY := bad.seen.change.1
  obtain ⟨u,n,ys,j,h,t,_⟩ := shape move
  have l : 3 = ys.length + 1 := congrArg (fun c : Here => c.rest.length) h
  have r : 1 = ys.length := congrArg (fun c : Here => c.rest.length) t
  omega

theorem extraGuardRejected (γ : GName) :
    ((D γ).tested afterY).blocks.size ≠ ((D γ).store afterY).blocks.size + 2 ∧
    ¬Whole γ (populated 7) input 7 7 [z] := by
  have paid := (paidStop γ).2.2
  refine ⟨by omega,?_⟩
  rintro ⟨out,h,bad,_⟩
  have good : out.blocks.size = (populated 7).blocks.size + 6 := h.size
  omega

/-- The same numeric cost is computable for an invalid reference.
    Reject that reference at support checking, before an advance. -/
theorem missingSupport (γ : GName) :
    (model γ (populated 7) receiver input .null 7).slots before = (D γ).slots before ∧
    ¬(model γ (populated 7) receiver input .null 7).Live before := by
  refine ⟨rfl,?_⟩
  intro bad
  obtain ⟨_,_,slot⟩ := bad.owns.2.2
  exact slot.nz rfl

theorem lostSuffixRejected (γ : GName) :
    ¬Whole γ (populated 7) input 7 6 [] ∧
    ∀ out, Result (populated 7) out receiver input 7 →
      out.blocks[z.root]? ≠ some none := by
  constructor
  · rintro ⟨_,_,_,bad,_⟩
    change [z] = [] at bad
    cases bad
  · intro out result
    have kept : out.blocks[z.root]? = some (some z.header) :=
      result.kept _ ⟨z,.head _,by unfold Node.owns; decide⟩
    rw [kept]
    intro eq
    cases eq

/-- The stale claim fixes the correct charge, but attempts to return
    the surviving payload at generation 1. It is inconsistent even as
    an update that discards all the other output tickets. -/
def StaleClaim (γ : GName) :=
  ∃ out, Result (populated 7) out receiver input 7 ∧ out.blocks.size = 14+6 ∧
    iprop(heap γ (populated 7) ∗ pre γ input 7 ⊢ |==>
      (heap γ out ∗ integer γ z.data 1 7))

theorem staleRejected : ¬∀ γ, StaleClaim γ := by
  intro bad
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜False⌝) from ?_).trans bupd_elim
  imod (filled 7).issue with ⟨%γ,H⟩
  obtain ⟨out,result,_,change⟩ := bad γ
  have alive : out.blocks[z.data.block]? = some (some (z.payload (.num 7))) :=
    result.kept _ ⟨z,.head _,by unfold Node.owns; decide⟩
  have reject : heap γ out ∗ integer γ z.data 1 7 ⊢ False :=
    Indexed.wrong_generation alive (by decide)
  imod change $$ H with H
  imodintro
  ihave %impossible := reject $$ H
  contradiction

#print axioms selectedLayout
#print axioms missingSupport
#print axioms lostSuffixRejected
#print axioms matched
#print axioms paidStop
#print axioms incompatible
#print axioms extraGuardRejected
#print axioms staleRejected
end Theseus.Tests.JointPartial.Witness
