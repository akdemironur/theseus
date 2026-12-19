import Theseus.Library.Ring.Attachment
import Theseus.Library.Ring.TagCleanup

/-! Implicit destruction starts with the enclosing object. The popper
and scalar fields end in reverse declaration order. All remain allocated
through the last field cleanup. -/
namespace Theseus.Library.Ring.Cleanup
open Logic Logic.Indexed

def setBlock (m : Memory) (j : Nat) (b : Block) : Memory :=
  {m with blocks := m.blocks.setIfInBounds j (some b)}

def ending (f : Fresh) (cells : CellMap) := {f.header .destroying with cells}

def ended (f : Fresh) (u : Field) (cells : CellMap) :=
  {u.image f cells with phase := Phase.ended}

def imageAt (f : Fresh) (n : Nat) (u : Field) (cells : CellMap) :=
  if u.number ≤ n then u.image f cells else ended f u cells

def popAt (f : Fresh) (n : Nat) (cells : CellMap) :=
  if n = 5 then {f.popper .live true with cells} else {f.popper .ended false with cells}

structure During (m : Memory) (f : Fresh) (cur : Memory) (n : Nat) : Prop where
  scopes : cur.scopes = m.scopes
  size : cur.blocks.size = m.blocks.size
  same : ∀ j, ¬ f.owns j → cur.blocks[j]? = m.blocks[j]?
  header : ∃ cells, cur.blocks[f.bs.size]? = some (some (ending f cells))
  popper : ∃ cells, cur.blocks[f.bs.size+6]? = some (some (popAt f n cells))
  members : ∀ u : Field, ∃ cells, cur.blocks[(u.addr f).block]? = some (some (imageAt f n u cells))

variable {p : Program} {k : Code} {vs : Stack} {m cur : Memory} {f : Fresh}

theorem start (h : Held f m) :
    ∃ out, To p (.live (.destroy "" (.loc f.site.loc) :: k) vs m)
      (.live (.destroyMembers (.loc f.site.loc) :: k) vs out) ∧ During m f out 5 := by
  obtain ⟨cells,root⟩ := h.header
  let next := setBlock m f.bs.size (ending f cells)
  have lt := (Array.getElem?_eq_some_iff.mp root).choose
  have nz : f.site.loc.block ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h.borrowed)
  refine ⟨next,Tag.destroy root nz rfl rfl rfl rfl rfl rfl,rfl,by simp [next,setBlock],
    ?_,⟨cells,by simp [next,setBlock,lt]⟩,?_,?_⟩
  · intro j ne
    have apart : f.bs.size ≠ j := by unfold Fresh.owns at ne; omega
    simp [next,setBlock,apart]
  · obtain ⟨c,pres⟩ := h.popper
    exact ⟨c,by simp [next,setBlock,pres,popAt]⟩
  · intro u
    obtain ⟨c,pres⟩ := h.member u
    have pos := u.address f
    have bound := u.bounded
    exact ⟨c,by simp [next,setBlock,pres,imageAt,show u.number ≤ 5 by omega,
      show f.bs.size ≠ (u.addr f).block by omega]⟩

def action (f : Fresh) (u : Field) : Instr := .destroy "" (.loc (u.addr f))

theorem order (d : During m f cur 5) :
    To p (.live (.destroyMembers (.loc f.site.loc) :: k) vs cur)
      (.live (.destroy "" (.loc f.site.popper) :: action f .front :: action f .limit ::
        action f .used :: action f .data :: .endObject (.loc f.site.loc) :: k) vs cur) := by
  obtain ⟨_,root⟩ := d.header
  obtain ⟨_,data⟩ := d.members .data
  obtain ⟨_,used⟩ := d.members .used
  obtain ⟨_,limit⟩ := d.members .limit
  obtain ⟨_,front⟩ := d.members .front
  obtain ⟨_,pop⟩ := d.popper
  refine Segment.one ?_ rfl
  change [State.live (memberCode (.loc f.site.loc) cur ++ k) vs cur] = _
  simp only [memberCode,Memory.memberActions,show f.site.loc.block = f.bs.size by rfl,
    root,ending,Fresh.header,Memory.fieldActions,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.filterMap_cons,List.filterMap_nil,Field.binding,
    Bind.bind,Option.bind,Pure.pure,data,used,limit,front,
    show f.site.popper.block = f.bs.size+6 by rfl,pop]
  rfl

theorem popper (d : During m f cur 5) :
    ∃ out, To p (.live (.destroy "" (.loc f.site.popper) :: k) vs cur) (.live k vs out) ∧
      During m f out 4 := by
  obtain ⟨cells,pres⟩ := d.popper
  let during := setBlock cur (f.bs.size+6) {f.popper .destroying true with cells}
  let out := setBlock during (f.bs.size+6) (popAt f 4 cells)
  have lt := (Array.getElem?_eq_some_iff.mp pres).choose
  have live : during.blocks[f.bs.size+6]? = some (some {f.popper .destroying true with cells}) :=
    by simp [during,setBlock,lt]
  have cleanup : during.finishDestruction (.loc f.site.popper) = out := by
    simp only [Memory.finishDestruction,show f.site.popper.block = f.bs.size+6 by rfl,live]
    rfl
  refine ⟨out,?_,d.scopes,by simp [out,during,setBlock,d.size],?_,?_,
    ⟨cells,by simp [out,during,setBlock,lt]⟩,?_⟩
  · refine (Tag.destroy (a := f.site.popper) (out := during) pres
      (Nat.succ_ne_zero _) rfl rfl rfl rfl rfl rfl).trans ?_
    refine (Tag.members ?_).trans (Tag.finish cleanup)
    simp only [Memory.memberActions,show f.site.popper.block = f.bs.size+6 by rfl,live]
    rfl
  · intro j ne
    have away : f.bs.size+6 ≠ j := by unfold Fresh.owns at ne; omega
    simp [out,during,setBlock,away,d.same j ne]
  · obtain ⟨c,h⟩ := d.header
    exact ⟨c,by simp [out,during,setBlock,h]⟩
  · intro u
    obtain ⟨c,h⟩ := d.members u
    have pos := u.address f
    have bound := u.bounded
    simp [imageAt,show u.number ≤ 5 by omega] at h
    exact ⟨c,by simp [out,during,setBlock,imageAt,bound.2,h,
      show f.bs.size+6 ≠ (u.addr f).block by omega]⟩

theorem scalar (u : Field) (d : During m f cur u.number) :
    ∃ out, To p (.live (action f u :: k) vs cur) (.live k vs out) ∧
      During m f out (u.number - 1) := by
  obtain ⟨cells,pres⟩ := d.members u
  rw [imageAt,ite_eq_left (Nat.le_refl _)] at pres
  have lt := (Array.getElem?_eq_some_iff.mp pres).choose
  have addr := u.address f
  have bounds := u.bounded
  have positive : (u.addr f).block ≠ 0 := by omega
  have valid : missingReplacement cur (.loc (u.addr f)) = none := by
    simp [missingReplacement,pres,Field.image,Field.pending]
  have ok : cur.implicitDestruction (.loc (u.addr f)) = .ok cur := by
    simp only [Memory.implicitDestruction,Memory.storageAt,pres,positive,↓reduceIte,
      Bind.bind,Except.bind]
    cases u <;> rfl
  let out := setBlock cur (u.addr f).block (ended f u cells)
  have now : out.blocks[(u.addr f).block]? = some (some (ended f u cells)) := by
    simp [out,setBlock,lt]
  refine ⟨out,?_,d.scopes,by simp [out,setBlock,d.size],?_,?_,?_,?_⟩
  · refine To.step (u := .live (.destroyMembers (.loc (u.addr f)) :: k) vs cur) ?_ ?_ ?_
    · change [autoDestroy p "" (.loc (u.addr f)) k vs cur] = _
      simp [autoDestroy,valid,destroyObject,ok]
    · simp [RollbackTrace.observe,action,pres]
    refine (Tag.members ?_).trans (Tag.finish ?_)
    · simp only [Memory.memberActions,pres]
      rfl
    · simp only [Memory.finishDestruction,pres]
      rfl
  · intro j ne
    have apart : (u.addr f).block ≠ j := by unfold Fresh.owns at ne; omega
    simp [out,setBlock,apart,d.same j ne]
  · obtain ⟨c,h⟩ := d.header
    exact ⟨c,by simp [out,setBlock,h,show (u.addr f).block ≠ f.bs.size by omega]⟩
  · obtain ⟨c,h⟩ := d.popper
    simp [popAt,show u.number ≠ 5 by omega] at h
    exact ⟨c,by simp [out,setBlock,popAt,h,show (u.addr f).block ≠ f.bs.size+6 by omega,
      show u.number-1 ≠ 5 by omega]⟩
  · intro g
    by_cases eq : g = u
    · subst g
      exact ⟨cells,by rw [imageAt,ite_eq_right (by omega)]; exact now⟩
    · obtain ⟨w,old⟩ := d.members g
      have distinct : g.number ≠ u.number := by
        intro e
        apply Field.apart f eq
        simp [Field.addr,e]
      have same : (g.number ≤ u.number - 1) ↔ g.number ≤ u.number := by omega
      refine ⟨w,?_⟩
      simp only [out,setBlock,Array.getElem?_setIfInBounds_ne (Field.apart f (Ne.symm eq)),old]
      simp [imageAt,same]

theorem members_done (h : Held f m) :
    ∃ cur, To p (.live (.destroy "" (.loc f.site.loc) :: k) vs m)
      (.live (.endObject (.loc f.site.loc) :: k) vs cur) ∧ During m f cur 0 := by
  obtain ⟨_,first,d⟩ := start (p := p) (k := k) (vs := vs) h
  let tail := Instr.endObject (.loc f.site.loc) :: k
  obtain ⟨_,a,ha⟩ := popper (p := p) (vs := vs) (k := action f .front ::
    action f .limit :: action f .used :: action f .data :: tail) d
  obtain ⟨_,b,hb⟩ := scalar (p := p) (vs := vs) (k := action f .limit ::
    action f .used :: action f .data :: tail) .front ha
  obtain ⟨_,c,hc⟩ := scalar (p := p) (vs := vs) (k := action f .used ::
    action f .data :: tail) .limit hb
  obtain ⟨_,e,he⟩ := scalar (p := p) (vs := vs) (k := action f .data :: tail) .used hc
  obtain ⟨_,z,done⟩ := scalar (p := p) (vs := vs) (k := tail) .data he
  exact ⟨_,first.trans ((order d).trans (a.trans (b.trans (c.trans (e.trans z))))),done⟩

end Theseus.Library.Ring.Cleanup
