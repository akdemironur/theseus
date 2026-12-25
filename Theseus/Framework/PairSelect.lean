import Theseus.Framework.Select
import Theseus.Library.Method
import Theseus.Library.Initializer
import Theseus.Framework.PairFrame
import Theseus.Framework.Projection

/-! A scalar allocation of a standard-layout record containing an int
    followed by a pointer. The two formal names, both members, the class,
    constructor, pointee and expression metadata are inputs. -/
namespace Theseus.Framework.Pair
open Logic Library Logic.Indexed

structure Schema where
  (cls ctor : String)
  pointee : Ty
  (first last valueArg pointerArg : String)
  (readValue valueSite readPointer pointerSite : Info)

namespace Schema
variable (q : Schema)
def ty := Ty.record q.cls
def ptr := Ty.ptr q.pointee
def data : Param := ⟨q.first,.int,false⟩
def link : Param := ⟨q.last,q.ptr,false⟩
def element : Record := {name := q.cls, fields := [q.data,q.link]}
private def lhs := Expr.cast q.readValue "LValueToRValue" (.var q.valueSite q.valueArg)
private def rhs := Expr.cast q.readPointer "LValueToRValue" (.var q.pointerSite q.pointerArg)
def definition : Func := ⟨q.ctor,
  [⟨"this",.ptr q.ty,false⟩,⟨q.valueArg,.int,false⟩,⟨q.pointerArg,q.ptr,false⟩],.void,
  .seq [.fieldInit q.data q.lhs,.fieldInit q.link q.rhs,.block []],true⟩
structure Valid : Prop where
  members : q.last ≠ q.first
  params : q.valueArg ≠ q.pointerArg
  left : "this" ≠ q.valueArg
  right : "this" ≠ q.pointerArg
  explicit : (match q.ctor.toList with | '{' :: '}' :: cs => String.ofList cs | _ => q.ctor) = q.ctor
  named : q.ctor.isEmpty = false
  dataName : Memory.isBaseSlot q.data = false
  linkName : Memory.isBaseSlot q.link = false
  layout : ∀ rs, Memory.layout rs (rs.length+1) q.element.fields = .ok ⟨16,8,[(0,4),(8,8)]⟩
end Schema

structure PairStorage where
  schema : Schema
  root : Nat
namespace PairStorage
variable (u : PairStorage)
def loc : Addr := ⟨u.root,0⟩
def data : Addr := ⟨u.root+1,0⟩
def next : Addr := ⟨u.root+2,0⟩
def header : Block :=
  { storage := .dynamic false, size := 1, ty := some u.schema.ty, fill := .uninit, cells := ∅,
    recordBytes := 16, destructor := some "",
    fields := [⟨u.schema.first,false,some u.data,0⟩,⟨u.schema.last,false,some u.next,8⟩] }
def member (offset : Nat) (t : Ty) (v : Value) : Block :=
  { storage := .member, size := 1, ty := some t, fill := .uninit
    position := some (u.root,offset), cells := (∅ : Std.TreeMap Nat Value).insert 0 v }
def payload (v : Value) := u.member 0 .int v
def link (v : Value) := u.member 8 u.schema.ptr v
end PairStorage

structure Allocation where
  schema : Schema
  mem : Memory
  value : Int
  tail : Addr

/-! Bind the receiver and constructor arguments. The caller proves both
    lookup equations using the selected layout and definition. -/

structure Selected (p : Program) (q : Schema) : Prop where
  valid : q.Valid
  found : p.funcs.find? (·.name == q.ctor) = some q.definition
  record : p.records.find? (·.name == q.cls) = some q.element

theorem Selected.ofLink {p : Program} (q : Schema) (ctor : Definition p) (owner : Layout p)
    (valid : q.Valid) (name : ctor.key = q.ctor) (body : ctor.fn = q.definition)
    (cls : owner.owner = q.cls) (layout : owner.record = q.element) : Selected p q :=
  ⟨valid,by rw [← name,← body]; exact ctor.found,by rw [← cls,← layout]; exact owner.found⟩

namespace Allocation
variable (f : Allocation)

def object : PairStorage := ⟨f.schema,f.mem.blocks.size⟩
private def temporary : Block := {f.object.header with storage := .auto, destructor := none}
private def building : Block := {f.temporary with phase := .constructing}
def pending (offset : Nat) (t : Ty) : Block :=
  {storage := .member, size := 1, ty := some t, phase := .reserved,
   position := some (f.object.root,offset), fill := .uninit, cells := ∅}

def payload (k : Nat) := if k = 0 then f.pending 0 .int else f.object.payload (.num f.value)
def pointer (k : Nat) := if k < 2 then f.pending 8 f.schema.ptr else f.object.link (.ptr f.tail)
def blocks (root : Block) (k : Nat) :=
  ((f.mem.blocks.push (some root)).push (some (f.payload k))).push (some (f.pointer k))

private def owned : Scope := {owned := [f.object.root]}
def started : Memory := ⟨f.blocks f.building 0,f.owned :: f.mem.scopes⟩
def receiver := Method.self f.schema.cls f.object.loc
private def dataArg := Method.param .int (.num f.value)
def tailArg := Method.param f.schema.ptr (.ptr f.tail)
def params : Scope :=
  {names := [(f.schema.pointerArg,⟨f.object.root+5,0⟩),(f.schema.valueArg,⟨f.object.root+4,0⟩),("this",⟨f.object.root+3,0⟩)],
   owned := [f.object.root+5,f.object.root+4,f.object.root+3]}
def stage (k : Nat) : Memory :=
  ⟨(((f.blocks f.building k).push (some f.receiver)).push (some f.dataArg)).push (some f.tailArg),
   f.params :: f.owned :: f.mem.scopes⟩
def complete : Memory := ⟨Object.holes (f.blocks f.building 2) 3,f.owned :: f.mem.scopes⟩
def registered : Memory := ⟨Object.holes (f.blocks f.temporary 2) 3,
  Memory.schedule f.owned f.object.loc "" :: f.mem.scopes⟩
def allocated : Memory := ⟨Object.holes (f.blocks f.object.header 2) 3,f.mem.scopes⟩

variable {f : Allocation} {p : Program}

private theorem reserve (space : f.object.root + 6 ≤ 2^31) :
    f.mem.enter.reserve .auto 1 [] .uninit (some f.schema.ty) =
      .ok (⟨f.mem.blocks.push (some {storage := .auto, size := 1, ty := some f.schema.ty, fill := .uninit, cells := ∅}),{} :: f.mem.scopes⟩, f.object.loc) := by
  have limit : ¬ f.mem.blocks.size ≥ 2^31 := by
    change ¬ f.object.root ≥ 2^31
    omega
  simp [Memory.reserve,Memory.enter,limit]
  rfl

theorem start (valid : f.schema.Valid) (nz : f.object.root ≠ 0) (space : f.object.root + 6 ≤ 2^31) :
    f.mem.enter.beginRecord f.schema.element.fields (some f.schema.ty) p.records none none false none =
      .ok (f.started,.loc f.object.loc) := by
  let blank : Block := {storage := .auto, size := 1, ty := some f.schema.ty, fill := .uninit, cells := ∅}
  let before : Memory := ⟨f.mem.blocks.push (some blank),{} :: f.mem.scopes⟩
  let first : Memory := ⟨before.blocks.push (some (f.pending 0 .int)),before.scopes⟩
  let last : Memory := ⟨first.blocks.push (some (f.pending 8 f.schema.ptr)),first.scopes⟩
  have storage : before.storageAt f.object.loc = .ok blank := by
    simp only [Memory.storageAt,PairStorage.loc,nz,↓reduceIte]
    simp [before,show f.object.root = f.mem.blocks.size from rfl]
  have layout : Memory.layout p.records (p.records.length+1) f.schema.element.fields =
      .ok ⟨16,8,[(0,4),(8,8)]⟩ := valid.layout _
  have data : before.reserveMember .int (f.object.root,0) 4 false = .ok (first,f.object.data) := by
    have bound : before.blocks.size = f.object.root+1 := Array.size_push _
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.object.root+1 ≥ 2147483648 by omega]
    rfl
  have ptr : first.reserveMember f.schema.ptr (f.object.root,8) 8 false = .ok (last,f.object.next) := by
    have bound : first.blocks.size = f.object.root+2 := by simp [first,before,object]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.object.root+2 ≥ 2147483648 by omega,Schema.ptr]
    rfl
  rw [Memory.beginRecord]
  have alloc : f.mem.enter.reserve .auto 1 [] .uninit (some f.schema.ty) = .ok (before,f.object.loc) :=
    reserve space
  simp only [Memory.retainedMember?,Memory.record,show f.mem.enter.scopes = {} :: f.mem.scopes from rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,alloc,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  simp only [Schema.element,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.object.loc.block = f.object.root by rfl,
    Schema.data,Schema.link,data,ptr,
    (show Memory.isBaseSlot ⟨f.schema.first,.int,false⟩ = false from valid.dataName),
    (show Memory.isBaseSlot ⟨f.schema.last,f.schema.ptr,false⟩ = false from valid.linkName),Bool.false_eq_true,↓reduceIte]
  simp [last,first,before,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

private theorem element (nz : f.object.root ≠ 0) :
    f.started.element f.object.loc = .ok f.building := by
  have present : f.started.blocks[f.object.root]? = some (some f.building) := by
    simp only [started,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,PairStorage.loc,present,nz,↓reduceIte]
  rfl

private theorem record_name (nz : f.object.root ≠ 0) :
    f.started.recordName (.ptr f.object.loc) = .ok f.schema.cls := by
  simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,element nz,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.building.elements = none from rfl]
  rfl

theorem enter (link : Selected p f.schema) (nz : f.object.root ≠ 0)
    (rt : f.mem.constantFloor = none) (space : f.object.root + 6 ≤ 2^31) (k : Code) (vs : Stack) :
    enterFunction p f.schema.ctor [.ptr f.object.loc,.num f.value,.ptr f.tail] k vs f.started =
      .ok (.live (.exec f.schema.definition.body :: .endCall f.schema.ctor .void :: .barrier :: k)
        vs (f.stage 0)) := by
  let a : RecordPair.Parameters :=
    ⟨f.schema.cls,f.object.loc,⟨f.schema.valueArg,.int,false⟩,.num f.value,
      ⟨f.schema.pointerArg,f.schema.ptr,false⟩,.ptr f.tail⟩
  have size : f.started.blocks.size = f.object.root + 3 := by simp [started,blocks,object]
  have frame : RecordPair.activation a f.started = f.stage 0 := by
    rw [RecordPair.activation,size]
    rfl
  rw [← frame]
  exact RecordPair.enterFrame (a := a) link.found rfl rt (record_name nz) (by omega) rfl rfl rfl rfl

def afterCtor (f : Allocation) (heap : Info) (k : Code) : Code :=
  .register "" (.loc f.object.loc) :: .heapObject heap :: k

def continuation (f : Allocation) (heap : Info) (k : Code) : Code :=
  .endCall f.schema.ctor .void :: .barrier :: .drop :: f.afterCtor heap k

theorem launch {heap ctor : Info} (ty : ctor.ty = f.schema.ty) (link : Selected p f.schema) (nz : f.object.root ≠ 0)
    (rt : f.mem.constantFloor = none) (space : f.object.root + 6 ≤ 2^31) (k : Code) (vs : Stack)
    (order : List Nat) (args : Stack)
    (hd : gather order args = ([.num f.value,.ptr f.tail],vs)) :
    launchCtor p ctor f.schema.ctor order
      (.heapObject heap :: k) args f.mem.enter false =
      .live (.exec f.schema.definition.body :: f.continuation heap k) vs (f.stage 0) := by
  let i := ctor
  have address : f.started.address (.loc f.object.loc) = .ok (.ptr f.object.loc) := by
    simp only [Memory.address,element nz,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have body : constructorBody p i f.schema.ctor f.schema.element (.loc f.object.loc)
      [.num f.value,.ptr f.tail] vs (f.afterCtor heap k) f.started =
      .ok (.live (.exec f.schema.definition.body :: f.continuation heap k) vs (f.stage 0)) := by
    simp only [constructorBody,show rowSetup i (.loc f.object.loc) f.schema.element.fields
      f.started = .ok [] by rfl,address,Bind.bind,Except.bind]
    have plain := link.valid.explicit
    generalize f.schema.ctor.toList = cs at plain ⊢
    split at plain
    · simp only [plain,link.valid.named,Bool.false_eq_true,↓reduceIte]
      exact enter link nz rt space _ _
    · simp only [link.valid.named,Bool.false_eq_true,↓reduceIte]
      exact enter link nz rt space _ _
  change constructObject p i f.schema.ctor order (.heapObject heap :: k)
    args f.mem.enter false = _
  unfold constructObject
  simp only [show i.ty = .record f.schema.cls from ty,link.record,hd]
  change Theseus.checked i ((f.mem.enter.beginRecord f.schema.element.fields (some f.schema.ty) p.records none
    none false none).bind (fun result => constructorBody p i f.schema.ctor f.schema.element
      result.2 [.num f.value,.ptr f.tail] vs (.register "" result.2 ::
        .heapObject heap :: k) result.1)) = _
  rw [start link.valid nz space]
  exact congrArg (Theseus.checked i) body

/-! Start both member lifetimes in declaration order. -/

private theorem root (nz : f.object.root ≠ 0) (k : Nat) :
    (f.stage k).element f.object.loc = .ok f.building := by
  have present : (f.stage k).blocks[f.object.root]? = some (some f.building) := by
    simp only [stage,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,PairStorage.loc,present,nz,↓reduceIte]
  rfl

private theorem owner (valid : f.schema.Valid) (nz : f.object.root ≠ 0) (k : Nat) :
    fieldOwner (f.stage k) none = .ok (.loc f.object.loc) := by
  let a : Addr := ⟨f.object.root+3,0⟩
  have present : (f.stage k).blocks[a.block]? = some (some f.receiver) := by
    simp only [stage,blocks,object,a,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have load : (f.stage k).load (.loc a) = .ok (.ptr f.object.loc) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,present,
      show a.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have name : (f.stage k).lookup "this" = .ok (.loc a) := by
    simp [stage,params,Memory.lookup,List.lookup,
      beq_eq_false_iff_ne.mpr valid.left,beq_eq_false_iff_ne.mpr valid.right]
    rfl
  simp only [fieldOwner,name,Bind.bind,Except.bind]
  simp only [load,Memory.deref,root nz k,Bind.bind,Except.bind]
  rfl

private theorem memberAt (nz : f.object.root ≠ 0) (k : Nat) :
    (f.stage k).recordAt f.object.loc = .ok (f.object.loc,f.building) := by
  simp only [Memory.recordAt,root nz,Bind.bind,Except.bind]
  rfl

/-- Both fields start from the same reserved scalar layout. -/
private theorem initPending {k offset : Nat} {ty : Ty} {a : Addr} (v : Value)
    (nz : a.block ≠ 0) (index : a.index = 0)
    (present : (f.stage k).blocks[a.block]? = some (some (f.pending offset ty))) :
    (f.stage k).initScalar a v = .ok {(f.stage k) with
      blocks := (f.stage k).blocks.setIfInBounds a.block (some (f.object.member offset ty v))} := by
  have element : (f.stage k).element a = .ok (f.pending offset ty) := by
    simp only [Memory.element,Memory.storageAt,present,nz,↓reduceIte]
    rw [index]
    rfl
  simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure,index]
  rfl

theorem init_data (nz : f.object.root ≠ 0) :
    (f.stage 0).initField (.loc f.object.loc) f.schema.data (.num f.value) = .ok (f.stage 1) := by
  have select : (f.stage 0).member (.loc f.object.loc) f.schema.first = .ok (.loc f.object.data) := by
    simp only [Memory.member,memberAt nz,Bind.bind,Except.bind]
    simp [building,temporary,PairStorage.header,object]
    rfl
  have present : (f.stage 0).blocks[f.object.data.block]? = some (some (f.pending 0 .int)) := by
    simp only [stage,blocks,object,PairStorage.data,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have init : (f.stage 0).initScalar f.object.data (.num f.value) = .ok (f.stage 1) := by
    rw [initPending (a := f.object.data) (.num f.value) (Nat.succ_ne_zero _) rfl present]
    simp (disch := omega) [stage,blocks,PairStorage.data,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  simp only [Memory.initField,Schema.data,select,init,Bind.bind,Except.bind]
  rfl

theorem init_next (valid : f.schema.Valid) (nz : f.object.root ≠ 0) :
    (f.stage 1).initField (.loc f.object.loc) f.schema.link (.ptr f.tail) = .ok (f.stage 2) := by
  have select : (f.stage 1).member (.loc f.object.loc) f.schema.last = .ok (.loc f.object.next) := by
    simp only [Memory.member,memberAt nz,Bind.bind,Except.bind]
    simp [building,temporary,PairStorage.header,object,
      beq_eq_false_iff_ne.mpr (Ne.symm valid.members)]
    rfl
  have present : (f.stage 1).blocks[f.object.next.block]? = some (some (f.pending 8 f.schema.ptr)) := by
    simp only [stage,blocks,object,PairStorage.next,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have init : (f.stage 1).initScalar f.object.next (.ptr f.tail) = .ok (f.stage 2) := by
    rw [initPending (a := f.object.next) (.ptr f.tail) (Nat.succ_ne_zero _) rfl present]
    simp (disch := omega) [stage,blocks,PairStorage.next,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  simp only [Memory.initField,Schema.link,select,init,Bind.bind,Except.bind]
  rfl

theorem init (valid : f.schema.Valid) (nz : f.object.root ≠ 0) (rt : f.mem.constantFloor = none) :
    Exec p f.schema.definition.body (f.stage 0) (f.stage 2) := by
  have x : Slot (f.stage 0) ⟨f.object.root+4,0⟩ f.dataArg 0 .int .live (.num f.value) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [stage,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have tail : Slot (f.stage 1) ⟨f.object.root+5,0⟩ f.tailArg 0 f.schema.ptr .live (.ptr f.tail) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [stage,blocks,object,Array.getElem?_push,Array.size_push]
    rfl
  have first : (f.stage 0).lookup f.schema.valueArg = .ok (.loc ⟨f.object.root+4,0⟩) := by
    simp [stage,params,Memory.lookup,List.lookup,beq_eq_false_iff_ne.mpr valid.params]
    rfl
  have last : (f.stage 1).lookup f.schema.pointerArg = .ok (.loc ⟨f.object.root+5,0⟩) := by
    simp [stage,params,Memory.lookup,List.lookup]
    rfl
  have data : Exec p (.fieldInit f.schema.data (f.schema.lhs))
      (f.stage 0) (f.stage 1) :=
    Initializer.scalar (eval_read (Eval.var first) x (by intro e; cases e))
      rfl (fun _ _ => rfl) (owner valid nz 0) (init_data nz)
  have next : Exec p (.fieldInit f.schema.link (f.schema.rhs))
      (f.stage 1) (f.stage 2) :=
    Initializer.scalar (eval_read (Eval.var last) tail (by intro e; cases e))
      rfl (fun _ _ => rfl) (owner valid nz 1) (init_next valid nz)
  intro k vs
  exact Arguments.seq.trans ((data _ _).trans ((next _ _).trans
    (Arguments.block.trans (To.leave rfl))))

/-! Retire the three automatic slots, complete the record, register it
    and transfer the temporary object to dynamic storage. -/

theorem retire (f : Allocation) : (f.stage 2).leave = f.complete := by
  let m := Memory.mk (f.blocks f.building 2) (f.owned :: f.mem.scopes)
  have size : m.blocks.size = f.object.root + 3 := by simp [m,blocks,object]
  exact retireThree (m := m) (scope := f.params)
    (t := .ptr f.schema.ty) (u := .int) (r := f.schema.ptr)
    (x := .ptr f.object.loc) (y := .num f.value) (z := .ptr f.tail) (by rw [size]; rfl)

theorem register (f : Allocation) :
    f.complete.onExit "" (.loc f.object.loc) = f.registered := by
  have present : f.complete.blocks[f.object.root]? = some (some f.building) := by
    simp only [complete,Object.holes,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,PairStorage.loc,present,
    show f.complete.scopes = f.owned :: f.mem.scopes from rfl]
  change Memory.mk (f.complete.blocks.setIfInBounds f.object.root (some f.temporary))
    (Memory.schedule f.owned f.object.loc "" :: f.mem.scopes) = _
  simp [complete,registered,Object.holes,blocks,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem transfer (nz : f.object.root ≠ 0) :
    f.registered.toHeap (.loc f.object.loc) = .ok (f.allocated.enter,.ptr f.object.loc) := by
  let slot : Memory.ResultSlot :=
    ⟨f.object.loc,f.temporary,Memory.schedule f.owned f.object.loc "",f.mem.scopes,""⟩
  have present : f.registered.blocks[f.object.root]? = some (some f.temporary) := by
    simp only [registered,Object.holes,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have equal : (f.object.loc == f.object.loc) = true := by
    change (f.object.root == f.object.root && true) = true
    simp
  have ok : Memory.Completed f.registered (.loc f.object.loc) slot := by
    refine ⟨rfl,rfl,present,nz,rfl,rfl,rfl,rfl,rfl,.head _,?_⟩
    simp [slot,Memory.schedule,Memory.exitsAt,equal,owned]
  have detached : slot.detach = {} := by
    simp [slot,Memory.ResultSlot.detach,Memory.schedule,Memory.exitsAt,owned,PairStorage.loc]
    exact equal
  have changeRoot : f.registered.transfer slot (.dynamic false) = f.allocated.enter := by
    unfold Memory.transfer
    rw [detached]
    change Memory.mk (f.registered.blocks.setIfInBounds f.object.root (some f.object.header))
      ({} :: f.mem.scopes) = _
    simp [registered,allocated,Memory.enter,Object.holes,blocks,object,Array.setIfInBounds,
      Array.set_push,Nat.add_assoc]
  simp only [Memory.toHeap,Memory.completed_iff.mpr ok,changeRoot]
  rfl

theorem make {heap ctor : Info} {lhs rhs : Expr} (ty : ctor.ty = f.schema.ty)
    (target : heap.ty = .ptr f.schema.ty)
    (notMain : f.schema.ctor ≠ "main")
    (link : Selected p f.schema) (nz : f.object.root ≠ 0)
    (rt : f.mem.constantFloor = none) (space : f.object.root + 6 ≤ 2^31)
    (x : Eval p lhs f.mem.enter (.num f.value) f.mem.enter)
    (tail : Eval p rhs f.mem.enter (.ptr f.tail) f.mem.enter) :
    Eval p (.newObj heap none (some (.construct ctor f.schema.ctor [lhs,rhs]))) f.mem.enter (.ptr f.object.loc) f.allocated.enter := by
  intro k vs
  refine To.step (u := .live (.eval (.construct ctor f.schema.ctor
      [lhs,rhs]) ::
      .heapObject heap :: k) vs f.mem.enter) ?_ rfl ?_
  · change [State.live (newObjectCode heap (some (.construct ctor f.schema.ctor [lhs,rhs])) ++ k) vs f.mem.enter] = _
    simp [newObjectCode,target,Schema.ty]
  refine (Initializer.two x tail (launch ty link nz rt space k vs)).trans ?_
  refine (init link.valid nz rt (p := p) (f.continuation heap k) vs).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: .drop :: f.afterCtor heap k)
    (.unit :: vs) (f.stage 2)) ?_ rfl ?_
  · change [fallthrough f.schema.ctor .void _ _ _] = _
    simp [fallthrough,notMain]
    rfl
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,stage,params,empty]
  rw [retire]
  refine (Segment.one rfl rfl).trans ?_
  refine To.step (u := .live (f.afterCtor heap k) vs f.complete) rfl rfl ?_
  refine (To.register "" (.loc f.object.loc)).trans ?_
  rw [register]
  refine Segment.one ?_ rfl
  change [heapObject heap k (.loc f.object.loc :: vs) f.registered] = _
  simp [heapObject,pop,transfer nz,Bind.bind,Except.bind,Pure.pure,Except.pure,Theseus.checked]

end Allocation

/-- Project two initializer sites and argument names. Selected.ofLink
    checks the whole function and layout against the resulting schema. -/
def describe {p : Program} (d : Definition p) : Part.Query Schema :=
  match d.fn.params, d.fn.body with
  | [⟨_,.ptr (.record cls),_⟩,a,b], .seq [
      .fieldInit x (.cast i _ (.var j _)),
      .fieldInit ⟨last,.ptr ty,_⟩ (.cast k _ (.var l _)),_] =>
      .ok ⟨cls,d.key,ty,x.id,last,a.id,b.id,i,j,k,l⟩
  | _,_ => .error [d.key,statementSite d.fn.body,"expected int and pointer initializers"]

end Theseus.Framework.Pair
