import Theseus.Framework.PairStorage

/-! Bind the receiver and constructor arguments. The caller proves both
    lookup equations using the selected layout and definition. -/
namespace Theseus.Framework.Pair
open Library Logic Logic.Indexed

structure Selected (p : Program) (q : Schema) : Prop where
  valid : q.Valid
  found : p.funcs.find? (·.name == q.ctor) = some q.definition
  record : p.records.find? (·.name == q.cls) = some q.element

theorem Selected.ofLink {p : Program} (q : Schema) (ctor : Definition p) (owner : Layout p)
    (valid : q.Valid) (name : ctor.key = q.ctor) (body : ctor.fn = q.definition)
    (cls : owner.owner = q.cls) (layout : owner.record = q.element) : Selected p q :=
  ⟨valid,by rw [← name,← body]; exact ctor.found,by rw [← cls,← layout]; exact owner.found⟩

namespace Allocation
variable {f : Allocation} {p : Program}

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
  have runtime : f.started.inConstant = false := by
    have ok : f.started.constantFloor = none := rt
    simp [Memory.inConstant,ok]
  let one : Memory :=
    ⟨f.started.blocks.push (some f.receiver),
     {names := [("this",⟨f.object.root+3,0⟩)], owned := [f.object.root+3]} :: f.started.scopes⟩
  let two : Memory :=
    ⟨one.blocks.push (some f.dataArg),
     {names := [(f.schema.valueArg,⟨f.object.root+4,0⟩),("this",⟨f.object.root+3,0⟩)],
      owned := [f.object.root+4,f.object.root+3]} :: f.started.scopes⟩
  have first : bindParam f.started.enter ⟨"this",.ptr f.schema.ty,false⟩ (.ptr f.object.loc) =
      .ok one := by
    have size : f.started.blocks.size = f.object.root+3 := by simp [started,blocks,object]
    have limit : ¬ f.started.blocks.size ≥ 2^31 := by omega
    simp [Memory.enter,bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have second : bindParam one ⟨f.schema.valueArg,.int,false⟩ (.num f.value) = .ok two := by
    have size : one.blocks.size = f.object.root+4 := by simp [one,started,blocks,object]
    have limit : ¬ one.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam two ⟨f.schema.pointerArg,f.schema.ptr,false⟩ (.ptr f.tail) = .ok (f.stage 0) := by
    have size : two.blocks.size = f.object.root+5 := by simp [two,one,started,blocks,object]
    have limit : ¬ two.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  simp [enterFunction,link.found,Schema.definition,runtime,record_name nz,
    List.foldlM,first,second,third,Bind.bind,Except.bind,Pure.pure,Except.pure]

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

end Allocation
end Theseus.Framework.Pair
