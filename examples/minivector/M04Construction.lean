import M03Charges

namespace Theseus.Library.Mini

-- Kernel reduction handles the byte comparisons in long Clang field keys.
def layoutData (v : Except Fault Memory.Layout) :=
  v.toOption.map fun l => (l.size,l.alignment,l.slots)

theorem layout_eq {v : Except Fault Memory.Layout} {l : Memory.Layout}
    (h : layoutData v = some (l.size,l.alignment,l.slots)) : v = .ok l := by
  cases v with
  | error => contradiction
  | ok a =>
    simp only [layoutData,Except.toOption,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    cases a
    cases l
    simp_all
end Theseus.Library.Mini

/-! A tracked new-expression constructs the object in a temporary
scope before transferring it to dynamic storage. The two scalar
members occupy distinct slots from the start of construction. -/
namespace Theseus.Library.Mini.Tracked

/-- A new-expression uses a fresh temporary scope. For a declaration the
placement instead records the local name and the enclosing runtime scope. -/
abbrev Placement := Option (String × Scope)

structure Build (placement : Placement := none) where
  m : Memory
  q : Plan
  value : Int

namespace Build
open Logic Logic.Indexed

variable {place : Placement} (f : Build place)

def planPtr := Ty.ptr planTy
def x : Item := ⟨f.m.blocks.size,f.value⟩
def temporary : Block :=
  {f.x.header .live with storage := .auto, destructor := none, localDecl := place.map Prod.fst}
def building : Block := {f.temporary with phase := .constructing}
def pending (offset : Nat) (t : Ty) : Block :=
  {storage := .member, size := 1, ty := some t, phase := .reserved,
   position := some (f.x.root,offset), fill := .uninit, cells := ∅}
def payload (k : Nat) := if k = 0 then f.pending 0 .int else
  OneField.member f.x.root 0 .int (.num f.value)
def pointer (k : Nat) := if k < 2 then f.pending 8 planPtr else
  OneField.member f.x.root 8 planPtr (.ptr f.q.loc)
def blocks (root : Block) (k : Nat) :=
  ((f.m.blocks.push (some root)).push (some (f.payload k))).push (some (f.pointer k))

def owned : Scope :=
  {(place.map Prod.snd).getD {owned := [f.x.root]} with constantStart := none}
def stage (k : Nat) : Memory := ⟨f.blocks f.building k,f.owned :: f.m.scopes⟩
abbrev started := f.stage 0
/-- Private slots comprise the receiver and any value parameter or
nested charge receiver. A pure move needs only the receiver. -/
def complete (count : Nat := 2) := Method.padded (f.stage 2) count
def registered (count : Nat := 2) : Memory := ⟨Object.holes (f.blocks f.temporary 2) count,
  Memory.schedule f.owned f.x.loc trackedDtorName :: f.m.scopes⟩
def allocated (count : Nat := 2) : Memory := ⟨Object.holes (f.blocks (f.x.header .live) 2) count,f.m.scopes⟩

@[simp] theorem size (k : Nat) : (f.stage k).blocks.size = f.m.blocks.size+3 := by
  simp [stage,blocks]

theorem prior (k j : Nat) (lt : j < f.m.blocks.size) :
    (f.stage k).blocks[j]? = f.m.blocks[j]? := by
  slot_lookup [stage,blocks]

theorem direct (k : Nat) (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    Method.Direct (f.stage k) f.x.loc f.building trackedCls := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,rt⟩
  slot_lookup [stage,blocks,Item.loc,x]

variable {f : Build} {p : Program}

private theorem reserve (space : f.x.root + 3 ≤ 2^31) :
    f.m.enter.reserve .auto 1 [] .uninit (some trackedTy) =
      .ok (⟨f.m.blocks.push (some {storage := .auto, size := 1, ty := some trackedTy, fill := .uninit, cells := ∅}),{} :: f.m.scopes⟩, f.x.loc) := by
  have limit : ¬ f.m.blocks.size ≥ 2^31 := by
    change ¬ f.x.root ≥ 2^31
    omega
  simp [Memory.reserve,Memory.enter,limit]
  rfl

theorem start (link : p = App.program) (nz : f.x.root ≠ 0) (space : f.x.root + 3 ≤ 2^31) :
    f.m.enter.beginRecord Source.trackedRecord.fields (some trackedTy) p.records none none false none =
      .ok (f.started,.loc f.x.loc) := by
  let blank : Block := {storage := .auto, size := 1, ty := some trackedTy, fill := .uninit, cells := ∅}
  let before : Memory := ⟨f.m.blocks.push (some blank),{} :: f.m.scopes⟩
  let first : Memory := ⟨before.blocks.push (some (f.pending 0 .int)),before.scopes⟩
  let last : Memory := ⟨first.blocks.push (some (f.pending 8 planPtr)),first.scopes⟩
  have storage : before.storageAt f.x.loc = .ok blank := by
    simp only [Memory.storageAt,Item.loc,nz,↓reduceIte]
    simp [before,show f.x.root = f.m.blocks.size from rfl]
  have layout : Memory.layout p.records (p.records.length+1) Source.trackedRecord.fields =
      .ok ⟨16,8,[(0,4),(8,8)]⟩ := by subst p; apply layout_eq; decide +kernel
  have data : before.reserveMember .int (f.x.root,0) 4 false = .ok (first,f.x.payload) := by
    have bound : before.blocks.size = f.x.root+1 := Array.size_push _
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.x.root+1 ≥ 2147483648 by omega]
    rfl
  have ptr : first.reserveMember (.ptr planTy) (f.x.root,8) 8 false = .ok (last,f.x.plan) := by
    have bound : first.blocks.size = f.x.root+2 := by simp [first,before,x]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.x.root+2 ≥ 2147483648 by omega,planTy]
    rfl
  rw [Memory.beginRecord]
  have alloc : f.m.enter.reserve .auto 1 [] .uninit (some trackedTy) = .ok (before,f.x.loc) :=
    reserve space
  simp only [Memory.retainedMember?,Memory.record,show f.m.enter.scopes = {} :: f.m.scopes from rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,alloc,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  simp only [Source.trackedRecord,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.x.loc.block = f.x.root by rfl,
    Source.value,Source.itemPlan,data,ptr,
    show Memory.isBaseSlot ⟨"field:Tracked/value",.int,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨"field:Tracked/plan",.ptr planTy,false⟩ = false by decide +kernel,Bool.false_eq_true,↓reduceIte]
  simp [last,first,before,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Build
end Theseus.Library.Mini.Tracked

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
    let mem := Method.frame trackedCls f.x.loc (.val "d1" f.value) (f.stage n)
    let sc := Method.scope (.val "d1" f.value) (f.stage n).blocks.size
    ⟨mem.blocks,{sc with names := ("d2",f.q.loc) :: sc.names} :: (f.stage n).scopes⟩

variable {f : Build place} {p : Program} {o : Origin} {y : Item} {id : String}

theorem frame_prior (n : Nat) (j : Nat) (lt : j < f.m.blocks.size) :
    (f.frame o n).blocks[j]? = f.m.blocks[j]? := by
  have bound : j < (f.stage n).blocks.size := by rw [size]; omega
  cases o
  · exact (Method.prior (cls := trackedCls) (a := f.x.loc) (arg := .val "d1" f.value) bound).trans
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
      (Method.prior (arg := .val "d1" f.value) (cls := trackedCls) (a := f.x.loc)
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
  have select := (root (o := o) 0 nz rt).member (id := "field:Tracked/value") (d := f.x.payload)
    (f := ⟨"field:Tracked/value",false,some f.x.payload,0⟩) rfl rfl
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
  have select := (root (o := o) 1 nz rt).member (id := "field:Tracked/plan") (d := f.x.plan)
    (f := ⟨"field:Tracked/plan",false,some f.x.plan,8⟩) rfl rfl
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
    (d.member (f := ⟨"field:Tracked/value",false,some src.payload,0⟩) ?_ rfl)) h.payload (by simp)
  rw [fields]; rfl

theorem Members.read_plan (h : Members m q src) (name : m.lookup id = .ok (.loc src.loc)) :
    Eval p (Source.sourceLoad s id Source.itemPlan) m (.ptr q.loc) m := by
  obtain ⟨_,d,fields⟩ := h.root
  refine eval_read (Eval.member (Eval.var name)
    (d.member (f := ⟨"field:Tracked/plan",false,some src.plan,8⟩) ?_ rfl)) h.plan (by simp)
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

theorem fresh_members (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    Members (f.stage 2) f.q f.x := by
  refine ⟨⟨_,f.direct 2 nz rt,rfl⟩,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,
    rfl,trivial,rt⟩,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩
  all_goals
    slot_lookup [stage,blocks,x,Item.payload,Item.plan]

end Build

end Theseus.Library.Mini.Tracked

/-! Entry from a new-expression. The stored value and the plan
reference are gathered in declaration order under either operand order. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

def publish (f : Build) (i : Info) (k : Code) :=
  Instr.register trackedDtorName (.loc f.x.loc) :: .heapObject i :: k

def endCopy (f : Build) (i : Info) (k : Code) :=
  Instr.endCall trackedCopyName .void :: .drop :: f.publish i k

variable {p : Program} {f : Build} {k : Code} {vs : Stack} {i : Info} {e : Expr}
  {s : String} {src : Item} {b : Budget}

theorem launch {order : List Nat} {stack args : Stack} {fn : String} {code : Code} {out : Memory}
    (link : p = App.program) (nz : f.x.root ≠ 0) (room : f.x.root + 3 ≤ 2^31)
    (hd : gather order stack = (args,vs))
    (body : constructorBody p (⟨trackedTy,.prvalue,s⟩ : Info) fn Source.trackedRecord (.loc f.x.loc)
      args vs (f.publish i k) f.started = .ok (.live code vs out)) :
    launchCtor p (⟨trackedTy,.prvalue,s⟩ : Info) fn order (.heapObject i :: k) stack f.m.enter false =
      .live code vs out := by
  let j := (⟨trackedTy,.prvalue,s⟩ : Info)
  change constructObject p j fn order (.heapObject i :: k) stack f.m.enter false = _
  unfold constructObject
  simp only [show j.ty = .record trackedCls from rfl,Source.tracked_def link,hd]
  change checked j ((f.m.enter.beginRecord Source.trackedRecord.fields (some trackedTy) p.records none
    none false none).bind (fun result => constructorBody p j fn Source.trackedRecord
      result.2 args vs (.register trackedDtorName result.2 :: .heapObject i :: k) result.1)) = _
  rw [start link nz room]
  exact congrArg (checked j) body

theorem copy_start (link : p = App.program) (plan : PlanAt f.m f.q b)
    (srcAt : Members f.m f.q src) (room : f.x.root + 4 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) :
    To p (.live (.eval (.construct (⟨trackedTy,.prvalue,s⟩ : Info) trackedCopyName [e]) ::
        .heapObject i :: k) vs f.m.enter)
      (.live (.exec Source.trackedCopy.body :: f.endCopy i k) vs (f.frame (.ref "d3" src) 0)) := by
  have nz := positive plan
  have rt := plan.destroyed.runtime
  have obj := f.direct 0 nz rt
  obtain ⟨hdr,source,_⟩ := srcAt.root
  have orig := source.transport (out := f.started)
    (f.prior 0 _ (Array.getElem?_eq_some_iff.mp source.present).choose) rt
  refine To.constructOne read (launch (args := [.loc src.loc]) link nz (by omega) rfl ?_)
  change (f.started.address (.loc f.x.loc)).bind (fun ptr =>
    enterFunction p trackedCopyName [ptr,.loc src.loc] (.drop :: f.publish i k) vs f.started) = _
  rw [obj.address]
  refine Method.enterFunction_eq (arg := .record "d3" trackedCls src.loc)
    (a := f.x.loc) (cls := trackedCls) (fn := trackedCopyName) (result := .void)
    (code := Source.trackedCopy.body) (barrier := false) (setup := []) (k := .drop :: f.publish i k)
    (m := f.started) (vs := vs) (Source.trackedCopy_def link) rt ?_ ⟨_,orig.element⟩ obj.recordName
  simpa [started,Method.Arg.cost,x] using room

end Theseus.Library.Mini.Tracked.Build

/-! Register after successful construction, then transfer the completed
object out of its temporary scope. The three fresh live blocks are followed by
the private slots retired by this particular constructor. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

variable {p : Program} {f : Build} {i : Info} {k : Code} {vs : Stack}
  {e arg : Expr} {s t : String} {b : Budget}

theorem register (f : Build) {count : Nat} :
    (f.complete count).onExit trackedDtorName (.loc f.x.loc) = (f.registered count) := by
  have present : (f.complete count).blocks[f.x.root]? = some (some f.building) := by
    change (Object.holes (f.blocks f.building 2) count)[f.x.root]? = _
    rw [Object.holes_at (by simp [blocks,x]; omega)]
    slot_lookup [blocks,x]
  simp only [Memory.onExit,Memory.markLive,Item.loc,present,
    show (f.complete count).scopes = f.owned :: f.m.scopes from rfl]
  change Memory.mk ((f.complete count).blocks.setIfInBounds f.x.root (some f.temporary))
    (Memory.schedule f.owned f.x.loc trackedDtorName :: f.m.scopes) = _
  simp only [complete,Method.padded,stage,registered]
  rw [LocalRetire.set_holes (by simp [blocks,x]; omega)]
  simp [blocks,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem transfer {count : Nat} (nz : f.x.root ≠ 0) :
    (f.registered count).toHeap (.loc f.x.loc) = .ok ((f.allocated count).enter,.ptr f.x.loc) := by
  let slot : Memory.ResultSlot :=
    ⟨f.x.loc,f.temporary,Memory.schedule f.owned f.x.loc trackedDtorName,f.m.scopes,trackedDtorName⟩
  have present : (f.registered count).blocks[f.x.root]? = some (some f.temporary) := by
    change (Object.holes (f.blocks f.temporary 2) count)[f.x.root]? = _
    rw [Object.holes_at (by simp [blocks,x]; omega)]
    slot_lookup [blocks,x]
  have equal : (f.x.loc == f.x.loc) = true := by
    change (f.x.root == f.x.root && true) = true
    simp
  have ok : Memory.Completed (f.registered count) (.loc f.x.loc) slot := by
    refine ⟨rfl,rfl,present,nz,rfl,rfl,rfl,rfl,rfl,.head _,?_⟩
    simp [slot,Memory.schedule,Memory.exitsAt,equal,owned]
  have detached : slot.detach = {} := by
    simp [slot,Memory.ResultSlot.detach,Memory.schedule,Memory.exitsAt,owned,Item.loc]
    exact equal
  have changeRoot : (f.registered count).transfer slot (.dynamic false) = (f.allocated count).enter := by
    unfold Memory.transfer
    rw [detached]
    change Memory.mk ((f.registered count).blocks.setIfInBounds f.x.root (some (f.x.header .live)))
      ({} :: f.m.scopes) = _
    simp only [registered,allocated,Memory.enter]
    rw [LocalRetire.set_holes (by simp [blocks,x]; omega)]
    simp [blocks,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  simp only [Memory.toHeap,Memory.completed_iff.mpr ok,changeRoot]
  rfl

theorem finish {count : Nat} (nz : f.x.root ≠ 0) :
    To p (.live (f.publish i k) vs (f.complete count))
      (.live k (.ptr f.x.loc :: vs) (f.allocated count).enter) := by
  refine (To.register trackedDtorName (.loc f.x.loc)).trans ?_
  rw [register]
  refine Segment.one ?_ rfl
  change [heapObject i k (.loc f.x.loc :: vs) (f.registered count)] = _
  simp [heapObject,pop,transfer nz,Bind.bind,Except.bind,Pure.pure,Except.pure,checked]

theorem earlier (f : Build) (j : Nat) (lt : j < f.m.blocks.size) (count : Nat := 2) :
    (f.allocated count).blocks[j]? = f.m.blocks[j]? := by
  simp only [allocated]
  rw [Object.holes_at (by simp [blocks]; omega)]
  slot_lookup [blocks]

@[simp] theorem extent (f : Build) : f.allocated.blocks.size = f.m.blocks.size+5 := by
  simp [allocated,blocks,Object.holes]

theorem ready (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) (count : Nat := 2) :
    ItemAt (f.allocated count) f.q f.x := by
  have a : Slot (f.allocated count) f.x.payload (OneField.member f.x.root 0 .int (.num f.x.value))
      0 .int .live (.num f.x.value) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [allocated]
    rw [Object.holes_at (by simp [blocks,x,Item.payload])]
    slot_lookup [blocks,x,Item.payload]
  have d : Slot (f.allocated count) f.x.plan (OneField.member f.x.root 8 planPtr (.ptr f.q.loc))
      0 planPtr .live (.ptr f.q.loc) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [allocated]
    rw [Object.holes_at (by simp [blocks,x,Item.plan])]
    slot_lookup [blocks,x,Item.plan]
  refine ⟨⟨⟨nz,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,⟨_,a.present⟩,
     ⟨_,d.present⟩⟩,a,d⟩
  simp only [allocated]
  rw [Object.holes_at (by simp [blocks,x,Item.loc]; omega)]
  slot_lookup [blocks,x,Item.loc]

end Theseus.Library.Mini.Tracked.Build

/-! Source-preserving field initialization and the nested call to
GrowthPlan::copy. The private receiver of the enclosing constructor is
still present when the failure plan is tested. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

abbrev inside (f : Build) (src : Item) := (f.frame (.ref "d3" src) 2).enter

def tail (f : Build) (i : Info) (k : Code) :=
  Instr.drop :: .leave :: f.endCopy i k

def adjusted (f : Build) (b : Budget) : Build :=
  {f with m := Charge.copy.updated f.m f.q b}

variable {p : Program} {f : Build} {i : Info} {src : Item} {e : Expr}
  {k : Code} {vs : Stack} {s t : String} {b : Budget}

@[simp] theorem inside_size (f : Build) (src : Item) :
    (f.inside src).blocks.size = f.m.blocks.size + 4 := by
  simp [inside,frame,Memory.enter,Method.frame,Method.Arg.attach]

theorem adjusted_x (f : Build) (b : Budget) : (f.adjusted b).x = f.x := by
  simp only [adjusted,Charge.updated,x]
  split <;> simp [Charge.write,put]

theorem adjusted_inside (h : PlanAt f.m f.q b) :
    Charge.copy.updated (f.inside src) f.q b = (f.adjusted b).inside src := by
  have lt : f.q.root+2 < f.m.blocks.size := (Array.getElem?_eq_some_iff.mp h.copies.present).choose
  have same : (f.adjusted b).building = f.building := by
    unfold building temporary; rw [adjusted_x]
  have blocksEq : (f.adjusted b).blocks (f.adjusted b).building 2 =
      (Charge.copy.updated (f.stage 2) f.q b).blocks := by
    rw [same]
    simp only [blocks,payload,pointer,adjusted_x]
    simp only [adjusted,Charge.updated,stage,blocks,payload,pointer]
    split <;> simp (disch := omega) [Charge.write,put,Charge.address,Array.setIfInBounds,Array.set_push,lt]
    repeat' first | rfl | omega | split
  have st : Charge.copy.updated (f.stage 2) f.q b = (f.adjusted b).stage 2 := by
    have sc : (Charge.copy.updated (f.stage 2) f.q b).scopes =
        ((f.adjusted b).stage 2).scopes := by
      simp only [stage,owned,adjusted_x]
      simp only [adjusted,Charge.updated]
      split <;> rfl
    exact (congrArg (fun bs => Memory.mk bs _) blocksEq.symm).trans (congrArg (Memory.mk _) sc)
  change Charge.copy.updated (Method.body trackedCls f.x.loc (.record "d3" trackedCls src.loc)
      (f.stage 2)) f.q b = Method.body trackedCls (f.adjusted b).x.loc (.record "d3" trackedCls src.loc)
        ((f.adjusted b).stage 2)
  rw [adjusted_x,← st]
  unfold Charge.updated
  split
  · exact Method.put_body (h.copies.transport (out := f.stage 2) (f.prior 2 _ lt) h.copies.runtime)
  · rfl

theorem inside_plan (h : PlanAt f.m f.q b) : PlanAt (f.inside src) f.q b :=
  h.transport (fun j _ lt => frame_prior (o := .ref "d3" src) 2 j lt) h.destroyed.runtime

theorem dispatch (plan : PlanAt f.m f.q b) (ordinary : Object.Ordinary k) :
    dispatchPhase (f.inside src) (.loc f.q.loc) (f.tail i k) = .loc f.q.loc := by
  have lt : f.q.root < f.m.blocks.size := (Array.getElem?_eq_some_iff.mp plan.layout.direct.present).choose
  have ne : (Value.loc f.x.loc == .loc f.q.loc) = false := by
    change (f.m.blocks.size == f.q.root && true) = false
    simp [Nat.ne_of_gt lt]
  have obj : Method.Direct (f.inside src) f.x.loc f.building trackedCls :=
    (f.direct 2 (positive plan) plan.destroyed.runtime).inside
  have recv : (f.inside src).receiver (.loc f.x.loc) = .ok (f.x.loc,f.building) := obj.recordAt
  have whole : (f.inside src).mostDerived (.loc f.x.loc) = .ok (.loc f.x.loc) := by
    simp only [Memory.mostDerived,recv,obj.derived,Option.getD_none,obj.element,Bind.bind,Except.bind]
    rfl
  simp only [dispatchPhase,tail,endCopy,publish,List.findSome?,whole,Except.toOption,ne,Bind.bind,Option.bind]
  exact ordinary _ _

theorem check (link : p = App.program) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (room : f.x.root + 4 ≤ 2^31) (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
        (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live (.invoke (Source.info "27:5" .void) copyName [0] :: f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k)
        (.ptr f.q.loc :: vs) (f.inside src)) := by
  let i := (⟨ptrTy,.prvalue,s⟩ : Info)
  refine To.step rfl rfl ((copy_start (s := t) (i := i) link plan h room read).trans ?_)
  obtain ⟨first,last⟩ := ref_fields (p := p) (id := "d3") h v (positive plan) (by decide)
      "26:37" "26:52"
  refine Arguments.seq.trans ((first _ _).trans ((last _ _).trans (Arguments.block.trans ?_)))
  let arg := Source.addr "27:5" planTy
    (Source.deref "27:5" planTy (Source.load "27:5" Source.itemPlan trackedTy))
  refine To.step (u := .live (.eval (.call (Source.info "27:5" .void) copyName [arg]) ::
    f.tail i k) vs (f.inside src)) rfl rfl ?_
  have mem := fresh_members (positive plan) plan.destroyed.runtime
  have atPlan := inside_plan (src := src) plan
  have receiver' : Receiver (f.inside src) f.x :=
    receiver (arg := .record "d3" trackedCls src.loc) mem (by change "d3" ≠ "this"; decide)
  have here : Members (f.inside src) f.q f.x := mem.in_body
  have call : Eval p arg (f.inside src) (.ptr f.q.loc) (f.inside src) :=
    Object.addressOf (Eval.dereference (here.plan_ptr receiver') atPlan.layout.direct.designate)
      atPlan.layout.direct.address
  exact Arguments.call1.trans (call _ _)

/-! The successful copy publishes only the fully constructed object.
The new block is fresh even when the copy source is an element of
the vector being grown. -/
theorem copy_finish :
    To p (.live (f.tail i k) (.unit :: vs) (Method.padded (f.inside src) 1))
      (.live (f.publish i k) vs f.complete) := by
  let mid := Method.padded (f.frame (.ref "d3" src) 2) 1
  refine To.step (u := .live (.leave :: f.endCopy i k) vs mid.enter) rfl rfl ?_
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .drop :: f.publish i k) (.unit :: vs) mid) rfl rfl ?_
  refine (Method.leave_padded (m := f.stage 2) (arg := .record "d3" trackedCls src.loc)
    (cls := trackedCls) (a := f.x.loc) rfl 1).trans ?_
  exact Segment.one rfl rfl

theorem new_copy (link : p = App.program) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (ok : b.Legal) (available : b.copies ≠ 0) (room : f.m.blocks.size + 5 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) (ordinary : Object.Ordinary k) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
          (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live k (.ptr f.x.loc :: vs) (f.adjusted b).allocated.enter) := by
  have nz := positive plan
  have room4 : f.x.root + 4 ≤ 2^31 := by change f.m.blocks.size + 4 ≤ 2^31; omega
  refine (check link plan h v room4 read).trans ?_
  have charged := Charge.success .copy (i := Source.info "27:5" .void) (order := [0])
    (stack := .ptr f.q.loc :: vs) (vs := vs) (k := f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k) link
    (inside_plan (src := src) plan) ok available rfl (dispatch plan ordinary) (by rw [inside_size]; exact room)
  rw [adjusted_inside plan] at charged
  have eq : f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k = (f.adjusted b).tail (⟨ptrTy,.prvalue,s⟩ : Info) k := by
    simp only [tail,endCopy,publish,adjusted_x]
  refine charged.trans ?_
  rw [eq,← f.adjusted_x b]
  exact copy_finish.trans (finish (by rw [adjusted_x]; exact nz))

theorem plan_preserved (plan : PlanAt f.m f.q b) : PlanAt f.allocated.enter f.q b :=
  plan.transport (fun j _ lt => f.earlier j lt) plan.destroyed.runtime

theorem copy_post (plan : PlanAt f.m f.q b) :
    PlanAt (f.adjusted b).allocated.enter f.q (b.spend .copy) ∧
    ItemAt (f.adjusted b).allocated.enter f.q f.x ∧
    (f.adjusted b).allocated.blocks.size = f.m.blocks.size+5 ∧
    (∀ j, ¬ f.q.owns j → Kept f.m (f.adjusted b).allocated.enter j) := by
  obtain ⟨charged,change⟩ := Charge.update .copy plan
  have after : PlanAt (f.adjusted b).m (f.adjusted b).q (b.spend .copy) := charged
  have size : (f.adjusted b).m.blocks.size = f.m.blocks.size := change.size
  have new := ready (positive after) after.destroyed.runtime
  refine ⟨plan_preserved after,?_,by rw [extent,size],?_⟩
  · have fresh := new.transport (out := (f.adjusted b).allocated.enter)
      (fun _ _ _ => rfl) after.destroyed.runtime
    rw [adjusted_x] at fresh
    exact fresh
  · intro j ne lt
    exact ((f.adjusted b).earlier j (by rwa [size])).trans (change.same j lt ne)

end Theseus.Library.Mini.Tracked.Build

/-! The copy hook may throw after both scalar initializers have run.
Member cleanup is required, but a destructor for the incomplete tracked
object must never run. The exception survives until the caller catches it. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {f : Build} {i : Info} {src : Item} {e : Expr}
  {k rest : Code} {vs : Stack} {s t : String} {b : Budget}

def ex (f : Build) := Catch.object (f.m.blocks.size+5)
def aborted (f : Build) := install f.complete (errorBlock 72)
def freed (f : Build) := TwoFields.erase f.aborted f.x.root
def failed (f : Build) := install (Method.padded f.m 5) (errorBlock 72)

theorem leave_copy (f : Build) (src : Item) :
    (install (Method.padded (f.frame (.ref "d3" src) 2) 1) (errorBlock 72)).leave =
      f.aborted := by
  let m := f.stage 2
  let tmp := install (Method.padded (install m (Method.self trackedCls f.x.loc)) 1) (errorBlock 72)
  have pres : tmp.blocks[m.blocks.size]? = some (some (Method.self trackedCls f.x.loc)) := by
    simp [tmp,Method.padded,Object.holes,install,Array.getElem?_push,-size]
    intro eq; omega
  change Method.release tmp m.blocks.size = install (Method.padded m 2) (errorBlock 72)
  rw [Method.release_param (t := .ptr trackedTy) (v := .ptr f.x.loc) pres]
  simp (disch := omega) [tmp,install,Method.padded,Object.holes,Array.setIfInBounds,Array.set_push,-size]
  repeat' first | rfl | omega | split

theorem unwind :
    To p (.live (.propagate f.ex :: f.tail i k) vs
          (install (Method.padded (f.inside src) 1) (errorBlock 72)))
      (.live (.destroyMembers (.loc f.x.loc) :: .propagate f.ex :: .heapObject i :: k)
        vs f.aborted) := by
  refine (Arguments.propagate (rest := f.endCopy i k) rfl rfl).trans ?_
  refine (Arguments.propagate (rest := .drop :: f.publish i k) rfl ?_).trans ?_
  · change (install (Method.padded (f.frame (.ref "d3" src) 2) 1) (errorBlock 72)).actions = []
    simp [Memory.actions,install,Method.padded,frame,Method.frame,Method.scope,Memory.noExits]
  change To p (.live _ vs
    (install (Method.padded (f.frame (.ref "d3" src) 2) 1) (errorBlock 72)).leave) _
  rw [leave_copy]
  exact Segment.one rfl rfl

theorem abandon :
    To p (.live (.destroyMembers (.loc f.x.loc) :: k) vs f.aborted)
      (.live k vs f.freed) := by
  have shape : TwoFields.Shape f.building f.x.root "field:Tracked/value" "field:Tracked/plan" 0 8 :=
    ⟨by simp [building,temporary],rfl,rfl,rfl,rfl⟩
  refine TwoFields.teardown (t := .int) (u := planPtr) (v := .num f.value) (w := .ptr f.q.loc)
    shape ?_ ?_ ?_ rfl rfl
  all_goals
    slot_lookup [aborted,install,complete,Method.padded,Object.holes,stage,blocks,x]

theorem retired (f : Build) :
    f.freed = {f.failed with scopes := f.owned :: f.m.scopes} := by
  simp (disch := omega) [freed,TwoFields.erase,aborted,failed,install,complete,Method.padded,
    stage,blocks,x,Object.holes,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem leave_failed (f : Build) : f.freed.leave = f.failed := by
  rw [retired]
  have dead : f.failed.blocks[f.x.root]? = some none := by
    slot_lookup [failed,install,Method.padded,Object.holes,x]
  change Method.release f.failed f.x.root = _
  have sz : f.failed.blocks.size = f.m.blocks.size+6 := by
    simp [failed,install,Method.padded,Object.holes]
  simp only [Method.release,dead,Memory.expire,sz]
  rw [Memory.retire,dead]

theorem new_failed (link : p = App.program) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (zero : b.copies = 0) (room : f.m.blocks.size + 6 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) (ordinary : Object.Ordinary k)
    (safe : escapesCleanup f.ex k = false) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
          (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live (.propagate f.ex :: .heapObject (⟨ptrTy,.prvalue,s⟩ : Info) :: k) vs f.freed) := by
  have room4 : f.x.root + 4 ≤ 2^31 := by change f.m.blocks.size + 4 ≤ 2^31; omega
  refine (check link plan h v room4 read).trans ?_
  have size : (f.inside src).blocks.size+1 = f.m.blocks.size+5 := by rw [inside_size]
  have raise := Charge.exception .copy (i := Source.info "27:5" .void) (order := [0])
    (stack := .ptr f.q.loc :: vs) (vs := vs) (k := f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k) link
    (inside_plan (src := src) plan) zero rfl (dispatch plan ordinary)
    (by rw [inside_size]; exact room) (by rw [size]; exact safe)
  rw [size] at raise
  exact raise.trans (unwind.trans abandon)

theorem failed_scope (link : p = App.program) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (zero : b.copies = 0) (room : f.m.blocks.size + 6 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) (ordinary : Object.Ordinary k)
    (safe : escapesCleanup f.ex k = false) (next : nextUnwind f.ex k = .cleanup [.leave] rest) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
          (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live (.propagate f.ex :: rest) vs f.failed) := by
  refine (new_failed link plan h v zero room read ordinary safe).trans ?_
  rw [← leave_failed]
  apply Arguments.propagate (by exact next)
  simp [retired,Memory.actions,owned,Memory.noExits]

end Theseus.Library.Mini.Tracked.Build

namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed Iris Iris.BI
variable {γ : GName} {m : Memory} {q : Plan} {f : Build} {b : Budget}

theorem new_slots (f : Build) {j : Nat} (lo : f.m.blocks.size + 3 ≤ j)
    (hi : j < f.allocated.blocks.size) : f.allocated.blocks[j]? = some none := by
  rw [extent] at hi
  slot_lookup [allocated,Object.holes,blocks]

end Theseus.Library.Mini.Tracked.Build
