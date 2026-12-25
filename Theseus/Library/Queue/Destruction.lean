import Theseus.MemoryLaws
import Theseus.Library.Queue.Contract
import Theseus.Library.Queue.Layout

/-! Implicit destruction. The enclosing record leaves its live phase
first. Scalar members end in reverse declaration order but their storage
remains until the enclosing record is retired. -/

namespace Theseus.Library.Queue
open Logic

private def setBlock (m : Memory) (j : Nat) (b : Block) : Memory :=
  {m with blocks := m.blocks.setIfInBounds j (some b)}

private def ending (s : Site) := {s.header with phase := Phase.destroying}

private def ended (s : Site) (u : Field) (v : Value) :=
  {u.block s v with phase := Phase.ended}

private def imageAt (s : Site) (n : Nat) (u : Field) (v : Value) :=
  if u.number ≤ n then u.block s v else ended s u v

private structure During (m : Memory) (s : Site) (cur : Memory) (n : Nat) : Prop where
  scopes : cur.scopes = m.scopes
  size : cur.blocks.size = m.blocks.size
  same : ∀ j, ¬ s.ownsBlock j → cur.blocks[j]? = m.blocks[j]?
  header : cur.blocks[s.root]? = some (some (ending s))
  members : ∀ u : Field, ∃ v,
    cur.blocks[(u.addr s).block]? = some (some (imageAt s n u v))

variable {p : Program} {k : Code} {vs : Stack} {m cur : Memory} {s : Site}

private theorem start_destruction (l : Layout m s) :
    let next := setBlock m s.root (ending s)
    To p (.live (.destroy "" (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: k) vs next) ∧ During m s next 4 := by
  intro next
  have atRoot : m.storageAt s.loc = .ok s.header := by
    simp [Memory.storageAt,Site.loc,l.nz,l.header]
  have ok : m.implicitDestruction (.loc s.loc) = .ok next := by
    simp only [Memory.implicitDestruction,Memory.beginDestruction,atRoot,Bind.bind,Except.bind]
    rfl
  have valid : missingReplacement m (.loc s.loc) = none := by
    simp [missingReplacement,Site.loc,l.header,Site.header]
  have lt : s.root < m.blocks.size := (Array.getElem?_eq_some_iff.mp l.header).choose
  have header : next.blocks[s.root]? = some (some (ending s)) := by simp [next,setBlock,lt]
  refine ⟨Segment.one ?_ ?_,rfl,by simp [next,setBlock],?_,header,?_⟩
  · change [autoDestroy p "" (.loc s.loc) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,Site.loc,l.header,header]
  · intro j ne
    have apart : s.root ≠ j := by unfold Site.ownsBlock at ne; omega
    simp [next,setBlock,apart]
  · intro u
    obtain ⟨v,pres⟩ := l.members u
    have within : u.number ≤ 4 := by cases u <;> decide
    exact ⟨v,by simp [imageAt,within,next,setBlock,Nat.ne_of_lt (u.address s).1,pres]⟩

private def fieldAction (s : Site) (u : Field) : Instr :=
  .destroy "" (.loc (u.addr s))

private theorem order (d : During m s cur 4) :
    To p (.live (.destroyMembers (.loc s.loc) :: k) vs cur)
      (.live (fieldAction s .count :: fieldAction s .head :: fieldAction s .capacity ::
        fieldAction s .data :: .endObject (.loc s.loc) :: k) vs cur) := by
  obtain ⟨_,data⟩ := d.members .data
  obtain ⟨_,cap⟩ := d.members .capacity
  obtain ⟨_,head⟩ := d.members .head
  obtain ⟨_,count⟩ := d.members .count
  refine Segment.one ?_ rfl
  change [State.live (memberCode (.loc s.loc) cur ++ k) vs cur] = _
  simp only [memberCode,Memory.memberActions,Site.loc,d.header,ending,Site.header,
    Memory.fieldActions,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.filterMap_cons,List.filterMap_nil,Field.binding,Bind.bind,Option.bind,
    Pure.pure,data,cap,head,count]
  rfl

private theorem step (u : Field) (d : During m s cur u.number) :
    ∃ out, To p (.live (fieldAction s u :: k) vs cur) (.live k vs out) ∧
      During m s out (u.number - 1) := by
  obtain ⟨v,pres⟩ := d.members u
  rw [imageAt,ite_eq_left (Nat.le_refl _)] at pres
  have lt := (Array.getElem?_eq_some_iff.mp pres).choose
  have positive := Nat.ne_of_gt (Nat.zero_lt_of_lt (u.address s).1)
  have valid : missingReplacement cur (.loc (u.addr s)) = none := by
    simp [missingReplacement,pres,Field.block]
  have ok : cur.implicitDestruction (.loc (u.addr s)) = .ok cur := by
    simp only [Memory.implicitDestruction,Memory.storageAt,pres,positive,↓reduceIte,
      Bind.bind,Except.bind]
    cases u <;> rfl
  let out := setBlock cur (u.addr s).block (ended s u v)
  have now : out.blocks[(u.addr s).block]? = some (some (ended s u v)) := by simp [out,setBlock,lt]
  refine ⟨out,?_,d.scopes,by simp [out,setBlock,d.size],?_,?_,?_⟩
  · refine To.step (u := .live (.destroyMembers (.loc (u.addr s)) :: k) vs cur) ?_ ?_ ?_
    · change [autoDestroy p "" (.loc (u.addr s)) k vs cur] = _
      simp [autoDestroy,valid,destroyObject,ok]
    · simp [RollbackTrace.observe,fieldAction,pres]
    refine To.step (u := .live (.endObject (.loc (u.addr s)) :: k) vs cur) ?_ rfl ?_
    · change [State.live (memberCode (.loc (u.addr s)) cur ++ k) vs cur] = _
      simp only [memberCode,Memory.memberActions,pres]
      rfl
    refine Segment.one ?_ rfl
    change [State.live k vs (cur.finishDestruction (.loc (u.addr s)))] = _
    simp only [Memory.finishDestruction,pres]
    rfl
  · intro j ne
    have addr := u.address s
    have apart : (u.addr s).block ≠ j := by unfold Site.ownsBlock at ne; omega
    simp [out,setBlock,apart,d.same j ne]
  · simp [out,setBlock,Ne.symm (Nat.ne_of_lt (u.address s).1),d.header]
  · intro g
    by_cases eq : g = u
    · subst g
      have pos : 0 < u.number := by cases u <;> decide
      exact ⟨v,by rw [imageAt,ite_eq_right (by omega)]; exact now⟩
    · obtain ⟨w,old⟩ := d.members g
      have distinct : g.number ≠ u.number := by
        intro e
        apply Field.apart s eq
        simp [Field.addr,e]
      have same : (g.number ≤ u.number - 1) ↔ g.number ≤ u.number := by omega
      refine ⟨w,?_⟩
      simp only [out,setBlock,Array.getElem?_setIfInBounds_ne (Field.apart s (Ne.symm eq)),old]
      simp [imageAt,same]

private theorem members_done (l : Layout m s) :
    ∃ cur, To p (.live (.destroy "" (.loc s.loc) :: k) vs m)
      (.live (.endObject (.loc s.loc) :: k) vs cur) ∧ During m s cur 0 := by
  obtain ⟨start,d⟩ := start_destruction (p := p) (k := k) (vs := vs) l
  let tail := Instr.endObject (.loc s.loc) :: k
  obtain ⟨_,a,h⟩ := step (p := p) (vs := vs) (k := fieldAction s .head ::
    fieldAction s .capacity :: fieldAction s .data :: tail) .count d
  obtain ⟨_,b,c⟩ := step (p := p) (vs := vs) (k := fieldAction s .capacity ::
    fieldAction s .data :: tail) .head h
  obtain ⟨_,e,v⟩ := step (p := p) (vs := vs) (k := fieldAction s .data :: tail) .capacity c
  obtain ⟨_,z,done⟩ := step (p := p) (vs := vs) (k := tail) .data v
  exact ⟨_,start.trans ((order d).trans (a.trans (b.trans (e.trans z)))),done⟩

private def cleared (bs : Object.StorageMap) (j : Nat) : Object.StorageMap :=
  ((((bs.setIfInBounds j none).setIfInBounds (j+1) none).setIfInBounds (j+2) none).setIfInBounds
    (j+3) none).setIfInBounds (j+4) none

private theorem retire_member {bs : Object.StorageMap} {j t : Nat} {u : Field} {v : Value}
    (h : bs[j]? = some (some (ended s u v))) :
    Memory.retire (t+1) bs j = bs.setIfInBounds j none := by
  rw [Memory.retire,h]
  rfl

private theorem retire_root (t : Nat) (header : cur.blocks[s.root]? = some (some (ending s))) :
    Memory.retire (t+1) cur.blocks s.root =
      Memory.retire t (Memory.retire t (Memory.retire t
        (Memory.retire t (cur.blocks.setIfInBounds s.root none) (s.root+1))
        (s.root+2)) (s.root+3)) (s.root+4) := by
  rw [Memory.retire,header]
  rfl

private theorem release (l : Layout m s) (d : During m s cur 0) :
    cur.finishDestruction (.loc s.loc) = ⟨cleared cur.blocks s.root,cur.scopes⟩ := by
  simp only [Memory.finishDestruction,Site.loc,d.header]
  change Memory.mk (Memory.retire cur.blocks.size cur.blocks s.root) cur.scopes = _
  have bound := l.bound
  rw [d.size]
  obtain ⟨t,size⟩ : ∃ t, m.blocks.size = t+1+1 := ⟨m.blocks.size-2,by omega⟩
  rw [size,retire_root (t+1) d.header]
  let j := s.root
  let bs := cur.blocks.setIfInBounds j none
  let bs₁ := bs.setIfInBounds (j+1) none
  let bs₂ := bs₁.setIfInBounds (j+2) none
  let bs₃ := bs₂.setIfInBounds (j+3) none
  obtain ⟨x,hx⟩ := d.members .data
  obtain ⟨y,hy⟩ := d.members .capacity
  obtain ⟨z,hz⟩ := d.members .head
  obtain ⟨w,hw⟩ := d.members .count
  have data : bs[j+1]? = some (some (ended s .data x)) := by
    simp only [bs,Array.getElem?_setIfInBounds_ne (by omega : j ≠ j+1)]
    exact hx
  have cap : bs₁[j+2]? = some (some (ended s .capacity y)) := by
    simp only [bs₁,bs,Array.getElem?_setIfInBounds_ne (by omega : j+1 ≠ j+2),
      Array.getElem?_setIfInBounds_ne (by omega : j ≠ j+2)]
    exact hy
  have head : bs₂[j+3]? = some (some (ended s .head z)) := by
    simp only [bs₂,bs₁,bs,Array.getElem?_setIfInBounds_ne (by omega : j+2 ≠ j+3),
      Array.getElem?_setIfInBounds_ne (by omega : j+1 ≠ j+3),
      Array.getElem?_setIfInBounds_ne (by omega : j ≠ j+3)]
    exact hz
  have count : bs₃[j+4]? = some (some (ended s .count w)) := by
    simp only [bs₃,bs₂,bs₁,bs,Array.getElem?_setIfInBounds_ne (by omega : j+3 ≠ j+4),
      Array.getElem?_setIfInBounds_ne (by omega : j+2 ≠ j+4),
      Array.getElem?_setIfInBounds_ne (by omega : j+1 ≠ j+4),
      Array.getElem?_setIfInBounds_ne (by omega : j ≠ j+4)]
    exact hw
  rw [retire_member data,retire_member cap,retire_member head,retire_member count]
  rfl

/-- The implicit cleanup takes all four members through the ended
phase, removes their storage with the root and leaves other blocks intact. -/
theorem Layout.destroy (l : Layout m s) :
    ∃ out, To p (.live (.destroy "" (.loc s.loc) :: k) vs m) (.live k vs out) ∧
      Destroyed s m out := by
  obtain ⟨cur,path,d⟩ := members_done (p := p) (k := k) (vs := vs) l
  refine ⟨cur.finishDestruction (.loc s.loc),path.trans (Segment.one rfl rfl),?_⟩
  rw [release l d]
  refine ⟨d.scopes,by simp [cleared,d.size],?_,?_⟩
  · intro j owned
    have bound := l.bound
    unfold Site.ownsBlock at owned
    simp only [cleared,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,d.size]
    repeat' first | rfl | omega | split
  · intro j ne
    rw [← d.same j ne]
    unfold Site.ownsBlock at ne
    simp only [cleared,Array.getElem?_setIfInBounds]
    repeat' first | rfl | omega | split

end Theseus.Library.Queue
