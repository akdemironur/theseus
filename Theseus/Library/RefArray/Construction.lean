import Theseus.Library.RefArray.Local
import Theseus.Library.RefArray.Link

/-! Check layout of the sole pointer member for all four selections.
Array decay takes place after reserving the aggregate. The object is
published only after the pointer has been initialized. -/
namespace Theseus.Library.RefArray
open Logic Logic.Indexed Logic.Indexed.Automatic

set_option maxRecDepth 5000 in
theorem Selection.layout (c : Selection) : PointerAggregate.Layout c.template.aggregate := by
  cases c <;> constructor <;> first | intro records; rfl' | decide +kernel

variable {α : Type} {E : Element α} {xs : List α} {f : Local} {d : Template} {p : Program}
  {δ : Symbols} {b : Block} {i j : Info}

theorem Local.decay (distinct : f.data.id ≠ f.name) (nz : f.extent ≠ 0)
    (length : xs.length = d.capacity) (positive : 0 < d.capacity) :
    let m := (f.frame (storage d E xs)).started d.aggregate
    Eval p (.cast i "ArrayToPointerDecay" (.var j f.data.id)) m (.ptr f.data.addr) m := by
  intro m
  refine Eval.cast (Eval.var (v := .loc f.data.addr) ?_) (by decide) ?_
  · simp [m,frame,PointerAggregate.Frame.started,PointerAggregate.Frame.stage,
      PointerAggregate.Frame.site,LocalAggregate.Site.named,named,Memory.lookup,
      List.lookup,beq_eq_false_iff_ne.mpr distinct]
    rfl
  · have present : m.blocks[f.extent]? = some (some (storage d E xs)) := by
      simp [m,PointerAggregate.Frame.started,PointerAggregate.Frame.stage,frame,
        Array.getElem?_push,extent]
      omega
    have bound : f.data.addr.index < (storage d E xs).size := by
      simp [Automatic.Site.addr,storage,Pointers.result,Pointers.active,length,positive]
    have el : m.element f.data.addr = .ok (storage d E xs) := by
      have nz' : f.data.addr.block ≠ 0 := nz
      simp [Memory.element,Memory.storageAt,nz',show m.blocks[f.data.addr.block]? = _ from present,bound]
    change m.address (.loc f.data.addr) = _
    simp [Memory.address,el,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl

theorem Local.layout (nz : f.extent ≠ 0) (rt : f.data.before.constantFloor = none)
    (length : xs.length = d.capacity) (positive : 0 < d.capacity) :
    Layout (f.after d (storage d E xs)) d (f.site d) := by
  let b := storage d E xs
  let g := f.frame b
  let obj := (g.shape d.aggregate).header .live
  have root : (f.after d b).blocks[(f.site d).loc.block]? = some (some obj) := by
    simp [after,site,obj,g,PointerAggregate.Frame.after,frame,Array.getElem_push,extent]
  have field : (f.after d b).blocks[(f.site d).field.block]? =
      some (some (g.ptrValue d.aggregate f.data.addr)) := by
    simp [after,site,g,PointerAggregate.Frame.after,frame,Array.getElem_push,extent]
  have runtime := Local.runtime (d := d) (b := b) rt
  refine ⟨⟨_,⟨Nat.succ_ne_zero _,root,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,runtime⟩,rfl,
    ⟨d.field,false,some (f.site d).field,0⟩,?_,rfl⟩,
    ⟨_,Nat.succ_ne_zero _,field,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime⟩,
    ⟨nz,positive,⟨_,Local.bufferAt,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩,runtime⟩,rfl,rfl,
    Nat.succ_ne_self _,by simp [Site.writes,site]⟩
  · simp [obj,OneField.Site.header,OneField.Site.field,PointerAggregate.Frame.shape,
      Template.aggregate,g,frame,site,extent]
  · simp [RefArray.storage,Pointers.result,Pointers.active,length,site]

theorem setup (checked : Matches p d δ) (layout : PointerAggregate.Layout d.aggregate) :
    Setup p d concrete E := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro f xs loc useAt distinct nz space length rt
  let g := f.frame (storage d E xs)
  have size : g.bs.size = f.extent + 1 := Local.frame_size _ _
  have positive : 0 < d.capacity := by have := checked.capacity; omega
  refine ⟨?_,Local.layout nz rt length positive⟩
  exact PointerAggregate.Frame.declare (d := d.aggregate) (f := g) (p := p)
    (i := ⟨d.ty,.prvalue,loc⟩) checked.record layout (by omega) (by omega) rfl
    (Local.decay distinct nz length positive)

theorem setup_link (link : Header.Linked library p) (c : Selection) :
    Setup p c.template concrete E := setup (linked link c) c.layout

end Theseus.Library.RefArray
