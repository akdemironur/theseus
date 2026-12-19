import Theseus.Library.Mini.TrackedFields

/-! Reading the source of a copy or move does not require access to
its owner. The source's scalar tickets and a live record suffice. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

variable {m : Memory} {p : Program} {src : Item} {q : Plan} {id s : String}
  {b : Budget} {place : Placement} {f : Build place}

theorem Members.read_value (h : Members m q src) (name : m.lookup id = .ok (.loc src.loc)) :
    Eval p (Source.sourceLoad s id Source.value) m (.num src.value) m := by
  obtain ⟨_,d,fields⟩ := h.root
  refine eval_read (Eval.member (Eval.var name)
    (d.member (f := ⟨"d5",false,some src.payload,0⟩) ?_ rfl)) h.payload (by simp)
  rw [fields]; rfl

theorem Members.read_plan (h : Members m q src) (name : m.lookup id = .ok (.loc src.loc)) :
    Eval p (Source.sourceLoad s id Source.itemPlan) m (.ptr q.loc) m := by
  obtain ⟨_,d,fields⟩ := h.root
  refine eval_read (Eval.member (Eval.var name)
    (d.member (f := ⟨"d6",false,some src.plan,8⟩) ?_ rfl)) h.plan (by simp)
  rw [fields]; rfl

namespace Build

theorem ref_name (n : Nat) :
    (f.frame (.ref id src) n).lookup id = .ok (.loc src.loc) := by
  simp [frame,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,List.lookup]
  rfl

theorem positive (h : PlanAt f.m f.q b) : f.x.root ≠ 0 := by
  have lt := (Array.getElem?_eq_some_iff.mp h.allocations.present).choose
  change f.m.blocks.size ≠ 0
  omega

theorem ref_fields (h : Members f.m f.q src) (v : f.value = src.value)
    (nz : f.x.root ≠ 0) (ne : id ≠ "this") (left right : String) :
    Exec p (.fieldInit Source.value (Source.sourceLoad left id Source.value))
      (f.frame (.ref id src) 0) (f.frame (.ref id src) 1) ∧
    Exec p (.fieldInit Source.itemPlan (Source.sourceLoad right id Source.itemPlan))
      (f.frame (.ref id src) 1) (f.frame (.ref id src) 2) := by
  have rt := h.plan.runtime
  have proper : ∀ i y, Origin.ref id src = .ref i y → i ≠ "this" := by
    intro i y eq
    cases eq
    exact ne
  have load := (source (o := .ref id src) 0 h).read_value (p := p) (s := left) (ref_name 0)
  rw [← v] at load
  exact ⟨Initializer.scalar load rfl (fun _ _ => rfl)
      (owner 0 nz rt proper) (write_value nz rt),
    Initializer.scalar ((source 1 h).read_plan (ref_name 1)) rfl (fun _ _ => rfl)
      (owner 1 nz rt proper) (write_plan nz rt)⟩

theorem direct_fields (plan : PlanAt f.m f.q b) :
    Exec p Source.trackedCtor.body (f.frame .direct 0) (f.frame .direct 2) := by
  have nz := positive plan
  have rt := plan.destroyed.runtime
  have proper : ∀ i y, Origin.direct = .ref i y → i ≠ "this" := by simp
  let mem := f.frame .direct 0
  let a : Addr := ⟨(f.stage 0).blocks.size+1,0⟩
  have first : mem.lookup "d3" = .ok (.loc a) := rfl
  have slot : Slot mem a (Method.param .int (.num f.value)) 0 .int .live (.num f.value) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [mem,frame,Method.frame,Method.Arg.attach,a,Array.getElem?_push,Array.size_push]; rfl
  have input : Eval p (Source.readVar "25:50" "d3") mem (.num f.value) mem :=
    eval_read (Eval.var first) slot (by simp)
  have write : Exec p (.fieldInit Source.value (Source.readVar "25:50" "d3")) mem (f.frame .direct 1) :=
    Initializer.scalar input rfl (fun _ _ => rfl) (owner 0 nz rt proper) (write_value nz rt)
  have second : (f.frame .direct 1).lookup "d4" = .ok (.loc f.q.loc) := rfl
  have ready : PlanAt (f.frame .direct 1) f.q b :=
    plan.transport (fun j _ lt => frame_prior 1 j lt) rt
  have ptr : Exec p (.fieldInit Source.itemPlan
      (Source.addr "25:59" planTy (Source.variableAt "25:60" "d4" planTy)))
      (f.frame .direct 1) (f.frame .direct 2) :=
    Initializer.scalar (Object.addressOf (Eval.var second) ready.layout.direct.address)
      rfl (fun _ _ => rfl) (owner 1 nz rt proper) (write_plan nz rt)
  intro k vs
  exact Arguments.seq.trans ((write _ _).trans ((ptr _ _).trans (Arguments.block.trans (To.leave rfl))))

theorem fresh_members (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    Members (f.stage 2) f.q f.x := by
  refine ⟨⟨_,f.direct 2 nz rt,rfl⟩,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,
    rfl,trivial,rt⟩,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩
  all_goals
    simp only [stage,blocks,x,Item.payload,Item.plan,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split

end Build
end Theseus.Library.Mini.Tracked
