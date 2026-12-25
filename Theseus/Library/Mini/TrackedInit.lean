import Theseus.Library.Mini.TrackedStorage

/-! Both constructors initialize the same pair of fields. The first
argument may be an ordinary integer or a reference to a tracked source.
A referenced source can be automatic or dynamically allocated. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

inductive Origin
  | direct
  | ref (id : String) (src : Item)

namespace Build

variable {place : Placement}

def frame (f : Build place) (o : Origin) (n : Nat) : Memory :=
  match o with
  | .ref id src => Method.frame trackedCls f.x.loc (.record id trackedCls src.loc) (f.stage n)
  | .direct =>
    let mem := Method.frame trackedCls f.x.loc (.val "d3" f.value) (f.stage n)
    let sc := Method.scope (.val "d3" f.value) (f.stage n).blocks.size
    ⟨mem.blocks,{sc with names := ("d4",f.q.loc) :: sc.names} :: (f.stage n).scopes⟩

variable {f : Build place} {p : Program} {o : Origin} {y : Item} {id : String}

theorem frame_prior (n : Nat) (j : Nat) (lt : j < f.m.blocks.size) :
    (f.frame o n).blocks[j]? = f.m.blocks[j]? := by
  have bound : j < (f.stage n).blocks.size := by rw [size]; omega
  cases o
  · exact (Method.prior (cls := trackedCls) (a := f.x.loc) (arg := .val "d3" f.value) bound).trans
      (f.prior n j lt)
  · rename_i id src
    exact (Method.prior (cls := trackedCls) (a := f.x.loc) (arg := .record id trackedCls src.loc) bound).trans
      (f.prior n j lt)

theorem frame_runtime (n : Nat) (rt : f.m.constantFloor = none) :
    (f.frame o n).constantFloor = none := by cases o <;> exact rt

theorem source (n : Nat) (h : Members f.m f.q y) : Members (f.frame o n) f.q y :=
  h.transport (fun j _ lt => frame_prior n j lt) (frame_runtime n h.plan.runtime)

theorem root (n : Nat) (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    Method.Direct (f.frame o n) f.x.loc f.building trackedCls := by
  cases o with
  | direct =>
    exact (f.direct n nz rt).transport
      (Method.prior (arg := .val "d3" f.value) (cls := trackedCls) (a := f.x.loc)
        (Array.getElem?_eq_some_iff.mp (f.direct n nz rt).present).choose) rt
  | ref id src =>
    exact (f.direct n nz rt).transport
      (Method.prior (arg := .record id trackedCls src.loc) (cls := trackedCls) (a := f.x.loc)
        (Array.getElem?_eq_some_iff.mp (f.direct n nz rt).present).choose) rt

theorem owner (n : Nat) (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none)
    (proper : ∀ i src, o = .ref i src → i ≠ "this") :
    fieldOwner (f.frame o n) none = .ok (.loc f.x.loc) := by
  let a : Addr := ⟨(f.stage n).blocks.size,0⟩
  let m := f.frame o n
  have lookup : m.lookup "this" = .ok (.loc a) := by
    cases o with
    | direct => rfl
    | ref id src =>
      have ne := (proper id src rfl).symm
      simp [m,frame,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,
        List.lookup,-size,beq_eq_false_iff_ne.mpr ne]
      rfl
  have self : m.blocks[a.block]? = some (some (Method.self trackedCls f.x.loc)) := by
    cases o <;> simp [m,frame,Method.frame,Method.Arg.attach,a,-size,Array.getElem?_push]
  have load : m.load (.loc a) = .ok (.ptr f.x.loc) := by
    have pos : a.block ≠ 0 := by simp [a]
    simp only [Memory.load,Memory.element,Memory.storageAt,pos,self,↓reduceIte]
    rfl
  have obj : m.element f.x.loc = .ok f.building := (root n nz rt).element
  change fieldOwner m none = _
  simp only [fieldOwner,lookup,load,Memory.deref,obj,Bind.bind,Except.bind]
  rfl

theorem write_value (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    (f.frame o 0).initField (.loc f.x.loc) Source.value (.num f.value) = .ok (f.frame o 1) := by
  have select := (root (o := o) 0 nz rt).member (id := "d5") (d := f.x.payload)
    (f := ⟨"d5",false,some f.x.payload,0⟩) rfl rfl
  have present : (f.frame o 0).blocks[f.x.payload.block]? = some (some (f.pending 0 .int)) := by
    cases o <;> simp only [frame,Method.frame,Method.Arg.attach,stage,blocks,x,
      Item.payload,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have element : (f.frame o 0).element f.x.payload = .ok (f.pending 0 .int) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.x.payload.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.frame o 0).initScalar f.x.payload (.num f.value) = .ok (f.frame o 1) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.x.payload.index = 0 ∧ (f.pending 0 .int).size = 1 ∧
        (f.pending 0 .int).phase = .reserved ∧ (f.pending 0 .int).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    cases o <;> simp (disch := omega) [frame,Method.frame,Method.Arg.attach,stage,blocks,
      Item.payload,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  simp only [Memory.initField,Source.value,select,init,Bind.bind,Except.bind]
  rfl

theorem write_plan (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    (f.frame o 1).initField (.loc f.x.loc) Source.itemPlan (.ptr f.q.loc) = .ok (f.frame o 2) := by
  have select := (root (o := o) 1 nz rt).member (id := "d6") (d := f.x.plan)
    (f := ⟨"d6",false,some f.x.plan,8⟩) rfl rfl
  have present : (f.frame o 1).blocks[f.x.plan.block]? = some (some (f.pending 8 planPtr)) := by
    cases o <;> simp only [frame,Method.frame,Method.Arg.attach,stage,blocks,x,
      Item.plan,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have element : (f.frame o 1).element f.x.plan = .ok (f.pending 8 planPtr) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.x.plan.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.frame o 1).initScalar f.x.plan (.ptr f.q.loc) = .ok (f.frame o 2) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.x.plan.index = 0 ∧ (f.pending 8 planPtr).size = 1 ∧
        (f.pending 8 planPtr).phase = .reserved ∧ (f.pending 8 planPtr).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    cases o <;> simp (disch := omega) [frame,Method.frame,Method.Arg.attach,stage,blocks,
      Item.plan,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  simp only [Memory.initField,Source.itemPlan,select,init,Bind.bind,Except.bind]
  rfl

end Build

/-! Reading the source of a copy or move does not require access to
its owner. The source's scalar tickets and a live record suffice. -/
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
    slot_lookup [stage,blocks,x,Item.payload,Item.plan]

end Build

end Theseus.Library.Mini.Tracked
