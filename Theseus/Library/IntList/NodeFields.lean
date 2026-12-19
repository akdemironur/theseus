import Theseus.Library.IntList.NodeLaunch

/-! The constructor initializes the payload first and the next
pointer second, starting the two scalar member lifetimes. -/
namespace Theseus.Library.IntList.Build
open Logic Logic.Indexed
variable {f : Build} {p : Program}

private theorem root (nz : f.node.root ≠ 0) (k : Nat) :
    (f.stage k).element f.node.loc = .ok f.building := by
  have present : (f.stage k).blocks[f.node.root]? = some (some f.building) := by
    simp only [stage,blocks,node,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,Node.loc,present,nz,↓reduceIte]
  rfl

private theorem owner (nz : f.node.root ≠ 0) (k : Nat) :
    fieldOwner (f.stage k) none = .ok (.loc f.node.loc) := by
  let a : Addr := ⟨f.node.root+3,0⟩
  have present : (f.stage k).blocks[a.block]? = some (some f.receiver) := by
    simp only [stage,blocks,node,a,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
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
    simp only [stage,blocks,node,Node.data,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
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
    simp only [stage,blocks,node,Node.next,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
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
    simp only [stage,blocks,node,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have tail : Slot (f.stage 1) ⟨f.node.root+5,0⟩ f.tailArg 0 ptrTy .live (.ptr f.tail) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [stage,blocks,node,Array.getElem?_push,Array.size_push]
    rfl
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
