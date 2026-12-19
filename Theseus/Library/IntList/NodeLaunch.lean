import Theseus.Library.IntList.NodeStorage

/-! Resolve the node declaration and its nonthrowing constructor from
the linked header. Bind each argument in declaration order, independently
of the operand evaluation permutation. -/
namespace Theseus.Library.IntList.Build
open Logic Logic.Indexed
variable {f : Build} {p : Program}

private theorem element (nz : f.node.root ≠ 0) :
    f.started.element f.node.loc = .ok f.building := by
  have present : f.started.blocks[f.node.root]? = some (some f.building) := by
    simp only [started,blocks,node,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,Node.loc,present,nz,↓reduceIte]
  rfl

private theorem record_name (nz : f.node.root ≠ 0) :
    f.started.recordName (.ptr f.node.loc) = .ok nodeCls := by
  simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,element nz,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.building.elements = none from rfl]
  rfl

theorem enter (link : Header.Linked library p) (nz : f.node.root ≠ 0)
    (rt : f.mem.constantFloor = none) (space : f.node.root + 6 ≤ 2^31) (k : Code) (vs : Stack) :
    enterFunction p nodeCtorName [.ptr f.node.loc,.num f.value,.ptr f.tail] k vs f.started =
      .ok (.live (.exec Source.nodeCtor.body :: .endCall nodeCtorName .void :: .barrier :: k)
        vs (f.stage 0)) := by
  have runtime : f.started.inConstant = false := by
    have ok : f.started.constantFloor = none := rt
    simp [Memory.inConstant,ok]
  let one : Memory :=
    ⟨f.started.blocks.push (some f.receiver),
     {names := [("this",⟨f.node.root+3,0⟩)], owned := [f.node.root+3]} :: f.started.scopes⟩
  let two : Memory :=
    ⟨one.blocks.push (some f.dataArg),
     {names := [("d0",⟨f.node.root+4,0⟩),("this",⟨f.node.root+3,0⟩)],
      owned := [f.node.root+4,f.node.root+3]} :: f.started.scopes⟩
  have first : bindParam f.started.enter ⟨"this",.ptr nodeTy,false⟩ (.ptr f.node.loc) =
      .ok one := by
    have size : f.started.blocks.size = f.node.root+3 := by simp [started,blocks,node]
    have limit : ¬ f.started.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have second : bindParam one ⟨"d0",.int,false⟩ (.num f.value) = .ok two := by
    have size : one.blocks.size = f.node.root+4 := by simp [one,started,blocks,node]
    have limit : ¬ one.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam two ⟨"d1",ptrTy,false⟩ (.ptr f.tail) = .ok (f.stage 0) := by
    have size : two.blocks.size = f.node.root+5 := by simp [two,one,started,blocks,node]
    have limit : ¬ two.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  simp [enterFunction,Source.nodeCtor_def link,Source.nodeCtor,runtime,record_name nz,
    List.foldlM,first,second,third,Bind.bind,Except.bind,Pure.pure,Except.pure]

def afterCtor (f : Build) (k : Code) : Code :=
  .register "" (.loc f.node.loc) :: .heapObject (Source.info "17:12") :: k

def continuation (f : Build) (k : Code) : Code :=
  .endCall nodeCtorName .void :: .barrier :: .drop :: f.afterCtor k

theorem launch (link : Header.Linked library p) (nz : f.node.root ≠ 0)
    (rt : f.mem.constantFloor = none) (space : f.node.root + 6 ≤ 2^31) (k : Code) (vs : Stack)
    (order : List Nat) (args : Stack)
    (hd : gather order args = ([.num f.value,.ptr f.tail],vs)) :
    launchCtor p (Source.info "17:16" nodeTy) nodeCtorName order
      (.heapObject (Source.info "17:12") :: k) args f.mem.enter false =
      .live (.exec Source.nodeCtor.body :: f.continuation k) vs (f.stage 0) := by
  let i := Source.info "17:16" nodeTy
  have address : f.started.address (.loc f.node.loc) = .ok (.ptr f.node.loc) := by
    simp only [Memory.address,element nz,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have body : constructorBody p i nodeCtorName Source.element (.loc f.node.loc)
      [.num f.value,.ptr f.tail] vs (f.afterCtor k) f.started =
      .ok (.live (.exec Source.nodeCtor.body :: f.continuation k) vs (f.stage 0)) := by
    change (f.started.address (.loc f.node.loc)).bind (fun ptr =>
      enterFunction p nodeCtorName [ptr,.num f.value,.ptr f.tail] (.drop :: f.afterCtor k) vs f.started) = _
    rw [address]
    exact enter link nz rt space _ _
  change constructObject p i nodeCtorName order (.heapObject (Source.info "17:12") :: k)
    args f.mem.enter false = _
  unfold constructObject
  simp only [show i.ty = .record nodeCls from rfl,Source.element_def link,hd]
  change checked i ((f.mem.enter.beginRecord Source.element.fields (some nodeTy) p.records none
    none false none).bind (fun result => constructorBody p i nodeCtorName Source.element
      result.2 [.num f.value,.ptr f.tail] vs (.register "" result.2 ::
        .heapObject (Source.info "17:12") :: k) result.1)) = _
  rw [start nz space]
  exact congrArg (checked i) body

end Theseus.Library.IntList.Build
