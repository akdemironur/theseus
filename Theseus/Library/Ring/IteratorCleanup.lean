import Theseus.Library.Ring.IteratorLifetime
import Theseus.Library.Ring.IteratorEndpoint

/-! Iterator member identities and cleanup shape survive writes to
the scalar contents. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed

abbrev Cells := Std.TreeMap Nat Value

def image (f : IteratorResult) (ty : Ty) (offset : Nat) (cells : Cells) : Block :=
  {f.pending ty offset with phase := .live,cells}

structure Held (f : IteratorResult) (m : Memory) : Prop where
  nz : f.bs.size ≠ 0
  root : ∃ cells, m.blocks[f.root]? = some (some {f.rootBlock .live with cells})
  index : ∃ cells, m.blocks[f.start]? = some (some (f.image .ulong 0 cells))
  parent : ∃ cells, m.blocks[f.start+1]? = some (some (f.image (.ptr (.record ringName)) 8 cells))

variable {f : IteratorResult} {m out : Memory} {a : Addr} {j : Nat} {p : Program} {k : Code}
  {vs : Stack}

theorem Held.preserve (h : Held f m)
    (keep : ∀ j b, f.owns j → m.blocks[j]? = some (some b) →
      ∃ cells, out.blocks[j]? = some (some {b with cells})) : Held f out := by
  obtain ⟨_,root⟩ := h.root
  obtain ⟨_,index⟩ := h.index
  obtain ⟨_,parent⟩ := h.parent
  have first := keep _ _ (.inl rfl) root
  have second := keep _ _ (.inr (.inl rfl)) index
  have third := keep _ _ (.inr (.inr rfl)) parent
  exact ⟨h.nz,first,second,third⟩

theorem Held.bound (h : Held f m) : f.start + 1 < m.blocks.size := by
  obtain ⟨_,pres⟩ := h.parent
  exact (Array.getElem?_eq_some_iff.mp pres).choose

theorem Held.live (h : Held f m) (rt : m.constantFloor = none) : Positioned f.site m := by
  obtain ⟨cells,root⟩ := h.root
  exact ⟨{f.rootBlock .live with cells},
    ⟨f.root_nz h.nz,root,Nat.zero_lt_one,rfl,rfl,rfl,rfl,rt⟩,rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩

def lifetime : IteratorLifetime iterator where
  held := Held
  preserve := Held.preserve
  active h := by
    obtain ⟨_,pres⟩ := h.root
    exact ⟨_,pres,rfl⟩
  bound := Held.bound
  live := Held.live

theorem after_held (nz : f.bs.size ≠ 0) : Held f (f.after a j) :=
  ⟨nz,⟨∅,allocated_root f a j .live none⟩,
    ⟨(f.indexAt j true).cells,after_index⟩,⟨(f.parentAt a true).cells,after_parent⟩⟩

theorem Held.changed {d : Nat} {W : Nat → Prop} (h : Held f m) (step : Changes m out d W) :
    Held f out :=
  h.preserve (fun j b _ => step.shape j b)

/-! Cleanup runs the member actions in reverse declaration order.
The parent pointer is a borrowed value. Its referent is never on the
iterator's list of owned storage. -/
def edit (m : Memory) (i : Nat) (b : Block) : Memory :=
  {m with blocks := m.blocks.setIfInBounds i (some b)}

def ended (f : IteratorResult) (ty : Ty) (offset : Nat) (cells : Cells) : Block :=
  {f.image ty offset cells with phase := .ended}

def ending (f : IteratorResult) (cells : Cells) : Block :=
  {f.rootBlock .destroying with cells}

theorem scalar {ty : Ty} {offset : Nat} {cells : Cells} (nz : a.block ≠ 0)
    (kind : ty = .ulong ∨ ty = .ptr (.record ringName))
    (pres : m.blocks[a.block]? = some (some (f.image ty offset cells))) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live k vs (edit m a.block (f.ended ty offset cells))) := by
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,pres,image,pending]
  have ok : m.implicitDestruction (.loc a) = .ok m := by
    simp only [Memory.implicitDestruction,Memory.storageAt,pres,nz,↓reduceIte,
      Bind.bind,Except.bind]
    rcases kind with rfl | rfl <;> rfl
  refine To.step (u := .live (.destroyMembers (.loc a) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,pres]
  refine (Tag.members ?_).trans (Tag.finish ?_)
  · simp only [Memory.memberActions,pres]
    rfl
  · simp only [Memory.finishDestruction,pres]
    rfl

def cleared (f : IteratorResult) (bs : Object.StorageMap) :=
  ((bs.setIfInBounds f.root none).setIfInBounds f.start none).setIfInBounds (f.start+1) none

private theorem retire_scalar {bs : Object.StorageMap} {ty : Ty} {offset t : Nat} {cells : Cells}
    (h : bs[j]? = some (some (f.ended ty offset cells))) :
    Memory.retire (t+1) bs j = bs.setIfInBounds j none := by
  rw [Memory.retire,h]
  rfl

private theorem retire_root (t : Nat) {cells : Cells}
    (header : m.blocks[f.root]? = some (some (f.ending cells))) :
    Memory.retire (t+1) m.blocks f.root =
      Memory.retire t (Memory.retire t (m.blocks.setIfInBounds f.root none) f.start)
        (f.start+1) := by
  rw [Memory.retire,header]
  rfl

theorem finish_root {r x y : Cells}
    (root : m.blocks[f.root]? = some (some (f.ending r)))
    (index : m.blocks[f.start]? = some (some (f.ended .ulong 0 x)))
    (parent : m.blocks[f.start+1]? = some (some (f.ended (.ptr (.record ringName)) 8 y))) :
    m.finishDestruction (.loc f.site.loc) = ⟨f.cleared m.blocks,m.scopes⟩ := by
  simp only [Memory.finishDestruction,show f.site.loc.block = f.root by rfl,root]
  change Memory.mk (Memory.retire m.blocks.size m.blocks f.root) m.scopes = _
  have bound := (Array.getElem?_eq_some_iff.mp parent).choose
  have lt := f.root_lt
  obtain ⟨t,size⟩ : ∃ t, m.blocks.size = t+1+1 := ⟨m.blocks.size-2,by omega⟩
  rw [size,retire_root (t+1) root]
  let bs := m.blocks.setIfInBounds f.root none
  have first : bs[f.start]? = some (some (f.ended .ulong 0 x)) := by
    simp (disch := omega) only [bs,Array.getElem?_setIfInBounds_ne,index]
  have last : (bs.setIfInBounds f.start none)[f.start+1]? =
      some (some (f.ended (.ptr (.record ringName)) 8 y)) := by
    simp (disch := omega) only [bs,Array.getElem?_setIfInBounds_ne,parent]
  rw [retire_scalar first,retire_scalar last]
  rfl

theorem destroy (h : Held f m) :
    ∃ out, To p (.live (.destroy "" (.loc f.site.loc) :: k) vs m) (.live k vs out) ∧
      f.Destroyed m out := by
  obtain ⟨r,root⟩ := h.root
  obtain ⟨x,index⟩ := h.index
  obtain ⟨y,parent⟩ := h.parent
  let ty := Ty.ptr (.record ringName)
  let enter := edit m f.root (f.ending r)
  let mid := edit enter (f.start+1) (f.ended ty 8 y)
  let done := edit mid f.start (f.ended .ulong 0 x)
  let out := Memory.mk (f.cleared done.blocks) done.scopes
  have lt := f.root_lt
  have bound := h.bound
  have atRoot : enter.blocks[f.root]? = some (some (f.ending r)) := by
    simp [enter,edit,show f.root < m.blocks.size by omega]
  have atIndex : enter.blocks[f.start]? = some (some (f.image .ulong 0 x)) := by
    simp [enter,edit,index,show f.root ≠ f.start by omega]
  have atParent : enter.blocks[f.start+1]? = some (some (f.image ty 8 y)) := by
    simp [enter,edit,parent,show f.root ≠ f.start+1 by omega,ty]
  have atMid : mid.blocks[f.start]? = some (some (f.image .ulong 0 x)) := by
    simp [mid,edit,atIndex]
  have atEnd : done.finishDestruction (.loc f.site.loc) = out := by
    refine finish_root (r := r) (x := x) (y := y) ?_ ?_ ?_
    · simp (disch := omega) only [done,mid,edit,Array.getElem?_setIfInBounds_ne,atRoot]
    · simp [done,mid,enter,edit,show f.start < m.blocks.size by omega]
    · simp [done,mid,enter,edit,bound,ty]
  refine ⟨out,?_,rfl,by simp [out,cleared,done,mid,enter,edit],?_,?_⟩
  · refine (Tag.destroy (out := enter) root (f.root_nz h.nz) rfl rfl rfl rfl rfl rfl).trans ?_
    let tail := Instr.endObject (.loc f.site.loc) :: k
    let actions := Instr.destroy "" (.loc f.site.parent) :: .destroy "" (.loc f.site.index) :: tail
    refine To.step (u := .live actions vs enter) ?_ rfl ?_
    · change [State.live (memberCode (.loc f.site.loc) enter ++ k) vs enter] = _
      simp only [memberCode,Memory.memberActions,site,atRoot,ending,rootBlock,
        Memory.fieldActions,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.filterMap_cons,List.filterMap_nil,Bind.bind,Option.bind,Pure.pure,atIndex,atParent]
      rfl
    refine (scalar (a := f.site.parent) (Nat.succ_ne_zero _) (.inr rfl) atParent).trans ?_
    exact (scalar (a := f.site.index) f.start_nz (.inl rfl) atMid).trans (Tag.finish atEnd)
  · intro i owned
    unfold owns at owned
    simp only [out,cleared,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,done,mid,enter,edit]
    repeat' first | rfl | omega | split
  · intro i ne
    unfold owns at ne
    simp (disch := omega) only [out,cleared,done,mid,enter,edit,Array.getElem?_setIfInBounds_ne]

end Theseus.Library.Ring.IteratorResult
