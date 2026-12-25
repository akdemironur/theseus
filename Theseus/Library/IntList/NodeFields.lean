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
    slot_lookup [started,blocks,node]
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

/-! The constructor initializes the payload first and the next
pointer second, starting the two scalar member lifetimes. -/
private theorem root (nz : f.node.root ≠ 0) (k : Nat) :
    (f.stage k).element f.node.loc = .ok f.building := by
  have present : (f.stage k).blocks[f.node.root]? = some (some f.building) := by
    slot_lookup [stage,blocks,node]
  simp only [Memory.element,Memory.storageAt,Node.loc,present,nz,↓reduceIte]
  rfl

private theorem owner (nz : f.node.root ≠ 0) (k : Nat) :
    fieldOwner (f.stage k) none = .ok (.loc f.node.loc) := by
  let a : Addr := ⟨f.node.root+3,0⟩
  have present : (f.stage k).blocks[a.block]? = some (some f.receiver) := by
    slot_lookup [stage,blocks,node,a]
  have load : (f.stage k).load (.loc a) = .ok (.ptr f.node.loc) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,present,
      show a.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  change ((f.stage k).load (.loc a)).bind (f.stage k).deref = _
  simp only [load,Memory.deref,root nz k,Bind.bind,Except.bind]
  rfl

theorem init_data (nz : f.node.root ≠ 0) :
    (f.stage 0).initField (.loc f.node.loc) Source.data (.num f.value) = .ok (f.stage 1) := by
  have select : (f.stage 0).member (.loc f.node.loc) "d2" = .ok (.loc f.node.data) := by
    simp only [Memory.member,Memory.recordAt,root nz,Bind.bind,Except.bind]
    rfl
  have present : (f.stage 0).blocks[f.node.data.block]? = some (some (f.pending 0 .int)) := by
    slot_lookup [stage,blocks,node,Node.data]
  have element : (f.stage 0).element f.node.data = .ok (f.pending 0 .int) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.node.data.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.stage 0).initScalar f.node.data (.num f.value) = .ok (f.stage 1) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.node.data.index = 0 ∧ (f.pending 0 .int).size = 1 ∧
        (f.pending 0 .int).phase = .reserved ∧ (f.pending 0 .int).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    simp (disch := omega) [stage,blocks,Node.data,node,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  simp only [Memory.initField,Source.data,select,init,Bind.bind,Except.bind]
  rfl

theorem init_next (nz : f.node.root ≠ 0) :
    (f.stage 1).initField (.loc f.node.loc) Source.link (.ptr f.tail) = .ok (f.stage 2) := by
  have select : (f.stage 1).member (.loc f.node.loc) "d3" = .ok (.loc f.node.next) := by
    simp only [Memory.member,Memory.recordAt,root nz,Bind.bind,Except.bind]
    rfl
  have present : (f.stage 1).blocks[f.node.next.block]? = some (some (f.pending 8 ptrTy)) := by
    slot_lookup [stage,blocks,node,Node.next]
  have element : (f.stage 1).element f.node.next = .ok (f.pending 8 ptrTy) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.node.next.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.stage 1).initScalar f.node.next (.ptr f.tail) = .ok (f.stage 2) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.node.next.index = 0 ∧ (f.pending 8 ptrTy).size = 1 ∧
        (f.pending 8 ptrTy).phase = .reserved ∧ (f.pending 8 ptrTy).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    simp (disch := omega) [stage,blocks,Node.next,node,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  simp only [Memory.initField,Source.link,select,init,Bind.bind,Except.bind]
  rfl

theorem init (nz : f.node.root ≠ 0) (rt : f.mem.constantFloor = none) :
    Exec p Source.nodeCtor.body (f.stage 0) (f.stage 2) := by
  have x : Slot (f.stage 0) ⟨f.node.root+4,0⟩ f.dataArg 0 .int .live (.num f.value) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    slot_lookup [stage,blocks,node]
  have tail : Slot (f.stage 1) ⟨f.node.root+5,0⟩ f.tailArg 0 ptrTy .live (.ptr f.tail) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    slot_lookup [stage,blocks,node]
  have data : Exec p (.fieldInit Source.data (Source.readVar "6:55" "d0" .int))
      (f.stage 0) (f.stage 1) :=
    Initializer.scalar (eval_read (Eval.var rfl) x (by intro e; cases e))
      rfl (fun _ _ => rfl) (owner nz 0) (init_data nz)
  have next : Exec p (.fieldInit Source.link (Source.readVar "6:64" "d1"))
      (f.stage 1) (f.stage 2) :=
    Initializer.scalar (eval_read (Eval.var rfl) tail (by intro e; cases e))
      rfl (fun _ _ => rfl) (owner nz 1) (init_next nz)
  intro k vs
  exact Arguments.seq.trans ((data _ _).trans ((next _ _).trans
    (Arguments.block.trans (To.leave rfl))))

end Theseus.Library.IntList.Build
