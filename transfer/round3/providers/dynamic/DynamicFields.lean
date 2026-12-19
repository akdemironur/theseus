import DynamicStorage
import Theseus.Framework.StackExtension

noncomputable section
namespace Transfer.Dynamic.FreshSite
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method

abbrev call (f : FreshSite) (m : Memory) := frame shape.name f.addr .none m
variable {f : FreshSite} {l r : Block}

theorem owner (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    fieldOwner (f.call (f.active l r)) none = .ok (.loc f.addr) := by
  let m := f.active l r
  have cell : (f.call m).element f.addr = .ok (header f.item .constructing) :=
    ((Framework.Extension.call shape.name f.addr .none).direct (direct nz rt)).element
  have read : (f.call m).load (.loc (loc m.blocks.size)) = .ok (.ptr f.addr) := by
    have positive : m.blocks.size ≠ 0 := by simp [m,active,image]
    have receiver : (f.call m).blocks[m.blocks.size]? = some (some (self shape.name f.addr)) := by
      simp [call,frame,Arg.attach]
    simp only [Memory.load,Memory.element,Memory.storageAt,loc,positive,receiver,↓reduceIte]
    rfl
  have named : (f.call m).lookup "this" = .ok (.loc (loc m.blocks.size)) := rfl
  change fieldOwner (f.call m) none = _
  simp only [fieldOwner,named,read,Memory.deref,cell,Bind.bind,Except.bind]
  rfl

theorem setLeft (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    (f.call f.start).initField (.loc f.addr) lhs (.ptr .null) = .ok (f.call f.first) := by
  have root : Direct (f.call f.start) f.addr (header f.item .constructing) shape.name :=
    (Framework.Extension.call shape.name f.addr .none).direct (direct nz rt)
  have select := root.member (id := leftName) (f := ⟨leftName,false,some (loc (f.bs.size+1)),0⟩) rfl rfl
  have raw : (f.call f.start).element (loc (f.bs.size+1)) = .ok (f.pending 0) := by
    have present : (f.call f.start).blocks[f.bs.size+1]? = some (some (f.pending 0)) := by
      simp only [call,frame,Arg.attach,start,active,image,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
    simp only [Memory.element,Memory.storageAt,loc,Nat.succ_ne_zero,present,↓reduceIte]
    rfl
  have init : (f.call f.start).initScalar (loc (f.bs.size+1)) (.ptr .null) = .ok (f.call f.first) := by
    simp only [Memory.initScalar,raw,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [call,frame,Arg.attach,start,first,active,image,loc,pending,Array.setIfInBounds,Array.set_push]
    rfl
  simp only [Memory.initField,lhs,select,init,Bind.bind,Except.bind]
  rfl

theorem setRight (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    (f.call f.first).initField (.loc f.addr) rhs (.ptr .null) = .ok (f.call f.both) := by
  have root : Direct (f.call f.first) f.addr (header f.item .constructing) shape.name :=
    (Framework.Extension.call shape.name f.addr .none).direct (direct nz rt)
  have select := root.member (id := rightName) (f := ⟨rightName,false,some (loc (f.bs.size+2)),8⟩) rfl rfl
  have raw : (f.call f.first).element (loc (f.bs.size+2)) = .ok (f.pending 8) := by
    have present : (f.call f.first).blocks[f.bs.size+2]? = some (some (f.pending 8)) := by
      simp only [call,frame,Arg.attach,first,active,image,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
    simp only [Memory.element,Memory.storageAt,loc,Nat.succ_ne_zero,present,↓reduceIte]
    rfl
  have init : (f.call f.first).initScalar (loc (f.bs.size+2)) (.ptr .null) = .ok (f.call f.both) := by
    simp only [Memory.initScalar,raw,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [call,frame,Arg.attach,first,both,active,image,loc,pending,Array.setIfInBounds,Array.set_push]
    rfl
  simp only [Memory.initField,rhs,select,init,Bind.bind,Except.bind]
  rfl

theorem register (f : FreshSite) :
    (padded f.both 1).onExit shape.dtor (.loc f.addr) = f.after := by
  have present : (padded f.both 1).blocks[f.addr.block]? = some (some (header f.item .constructing)) := by
    simp only [padded,both,active,image,addr,loc,Object.holes,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,present,
    show (padded f.both 1).scopes = f.named :: f.rest by rfl]
  change Memory.mk ((padded f.both 1).blocks.setIfInBounds f.bs.size (some (header f.item .live)))
    (Memory.schedule f.named f.addr shape.dtor :: f.rest) = _
  simp [padded,both,active,image,Object.holes,Array.setIfInBounds,Array.set_push,
    show f.bs.size < f.bs.size+1+1 by omega,show f.bs.size < f.bs.size+1+1+1 by omega,
    show f.bs.size < f.bs.size+1+1+1+1 by omega]
  rfl
end Transfer.Dynamic.FreshSite
