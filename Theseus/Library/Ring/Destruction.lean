import Theseus.Library.Ring.Cleanup
import Theseus.Library.Ring.Borrow
import Theseus.Library.Ring.Operations

/-! Release the ended subobjects and then expose only the caller's
range. The returned cells include unused slots and overwritten values
as stored after the last call. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {k : Code} {vs : Stack} {m cur : Memory} {f : Fresh}

namespace Cleanup

def cleared (bs : Object.StorageMap) (j : Nat) : Object.StorageMap :=
  (((((bs.setIfInBounds j none).setIfInBounds (j+2) none).setIfInBounds (j+3) none).setIfInBounds
    (j+4) none).setIfInBounds (j+5) none).setIfInBounds (j+6) none

private theorem retire_member {bs : Object.StorageMap} {j t : Nat} {u : Field} {cells : CellMap}
    (h : bs[j]? = some (some (ended f u cells))) :
    Memory.retire (t+1) bs j = bs.setIfInBounds j none := by
  rw [Memory.retire,h]
  rfl

private theorem retire_popper {bs : Object.StorageMap} {j t : Nat} {cells : CellMap}
    (h : bs[j]? = some (some (popAt f 0 cells))) :
    Memory.retire (t+1) bs j = bs.setIfInBounds j none := by
  rw [Memory.retire,h]
  rfl

private theorem retire_root (t : Nat) {cells : CellMap}
    (header : cur.blocks[f.bs.size]? = some (some (ending f cells))) :
    Memory.retire (t+1) cur.blocks f.bs.size =
      let j := f.bs.size
      Memory.retire t (Memory.retire t (Memory.retire t (Memory.retire t
        (Memory.retire t (cur.blocks.setIfInBounds j none) (j+2)) (j+3)) (j+4)) (j+5)) (j+6) := by
  rw [Memory.retire,header]
  rfl

theorem release (h : Held f m) (d : During m f cur 0) :
    cur.finishDestruction (.loc f.site.loc) = ⟨cleared cur.blocks f.bs.size,cur.scopes⟩ := by
  obtain ⟨_,root⟩ := d.header
  simp only [Memory.finishDestruction,show f.site.loc.block = f.bs.size by rfl,root]
  change Memory.mk (Memory.retire cur.blocks.size cur.blocks f.bs.size) cur.scopes = _
  have bound := h.bound
  rw [d.size]
  obtain ⟨t,size⟩ : ∃ t, m.blocks.size = t+1+1 := ⟨m.blocks.size-2,by omega⟩
  rw [size,retire_root (t+1) root]
  let j := f.bs.size
  let bs := cur.blocks.setIfInBounds j none
  let bs₁ := bs.setIfInBounds (j+2) none
  let bs₂ := bs₁.setIfInBounds (j+3) none
  let bs₃ := bs₂.setIfInBounds (j+4) none
  let bs₄ := bs₃.setIfInBounds (j+5) none
  obtain ⟨x,hx⟩ := d.members .data
  obtain ⟨y,hy⟩ := d.members .used
  obtain ⟨z,hz⟩ := d.members .limit
  obtain ⟨w,hw⟩ := d.members .front
  obtain ⟨a,ha⟩ := d.popper
  have data : bs[j+2]? = some (some (ended f .data x)) := by
    simp (disch := omega) only [bs,Array.getElem?_setIfInBounds_ne]
    exact hx
  have used : bs₁[j+3]? = some (some (ended f .used y)) := by
    simp (disch := omega) only [bs₁,bs,Array.getElem?_setIfInBounds_ne]
    exact hy
  have cap : bs₂[j+4]? = some (some (ended f .limit z)) := by
    simp (disch := omega) only [bs₂,bs₁,bs,Array.getElem?_setIfInBounds_ne]
    exact hz
  have front : bs₃[j+5]? = some (some (ended f .front w)) := by
    simp (disch := omega) only [bs₃,bs₂,bs₁,bs,Array.getElem?_setIfInBounds_ne]
    exact hw
  have pop : bs₄[j+6]? = some (some (popAt f 0 a)) := by
    simp (disch := omega) only [bs₄,bs₃,bs₂,bs₁,bs,Array.getElem?_setIfInBounds_ne]
    exact ha
  dsimp only
  rw [retire_member data,retire_member used,retire_member cap,retire_member front,retire_popper pop]
  rfl

theorem destroy (h : Held f m) :
    ∃ out, To p (.live (.destroy "" (.loc f.site.loc) :: k) vs m) (.live k vs out) ∧
      Destroyed f m out := by
  obtain ⟨cur,path,d⟩ := members_done (p := p) (k := k) (vs := vs) h
  refine ⟨cur.finishDestruction (.loc f.site.loc),path.trans (Segment.one rfl rfl),?_⟩
  rw [release h d]
  refine ⟨d.scopes,by simp [cleared,d.size],?_,?_⟩
  · intro j owned
    have bound := h.bound
    unfold Fresh.owns at owned
    simp only [cleared,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,d.size]
    repeat' first | rfl | omega | split
  · intro j ne
    rw [← d.same j ne]
    unfold Fresh.owns at ne
    simp (disch := omega) only [cleared,Array.getElem?_setIfInBounds_ne]

end Cleanup

theorem destroy_spec : Destroy p concrete attached := by
  intro f γ n xs m k vs h live
  change Held f m at h
  change Live f.site n m at live
  dsimp only [concrete]
  obtain ⟨out,path,d⟩ := Cleanup.destroy (p := p) (k := k) (vs := vs) h
  refine Rule.lift (exit := .fall) (out := out) path ?_
  iintro ⟨H,A⟩
  imod return_borrow h live d $$ [$H $A] with ⟨H,%cells,%post,B⟩
  imodintro
  iframe H
  iexists cells
  iframe B
  ipureintro
  exact ⟨rfl,rfl,d,post⟩

theorem spec (link : Header.Linked library p) : Spec p concrete attached :=
  ⟨operations link,construct_spec link,destroy_spec⟩

end Theseus.Library.Ring
