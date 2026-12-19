import Theseus.Library.OneField

/-! End two scalar members in reverse construction order. Their storage
remains present until the complete object's end instruction releases
the root and both subobjects. -/
namespace Theseus.Library.TwoFields
open Logic OneField

def erase (m : Memory) (root : Nat) : Memory :=
  {m with blocks := ((m.blocks.setIfInBounds root none).setIfInBounds
    (root+1) none).setIfInBounds (root+2) none}

def owns (root j : Nat) := root ≤ j ∧ j ≤ root+2

variable {m : Memory} {j root : Nat} {b : Block} {a d : String}
  {i l : Nat} {t u : Ty} {v w : Value} {p : Program} {k : Code} {vs : Stack}

@[simp] theorem size : (erase m root).blocks.size = m.blocks.size := by simp [erase]

theorem dead (bound : root+2 < m.blocks.size) (inside : owns root j) :
    (erase m root).blocks[j]? = some none := by
  unfold owns at inside
  have eq : j = root ∨ j = root+1 ∨ j = root+2 := by omega
  rcases eq with eq|eq|eq <;> subst j <;>
    simp [erase,bound,show root+1 < m.blocks.size by omega,show root < m.blocks.size by omega]

theorem other (outside : ¬owns root j) : (erase m root).blocks[j]? = m.blocks[j]? := by
  unfold owns at outside
  simp [erase,show root+2 ≠ j by omega,show root+1 ≠ j by omega,show root ≠ j by omega]

theorem erased (inside : owns root j) (c : Block) :
    erase (replace m j c) root = erase m root := by
  unfold erase replace
  congr 1
  apply Array.ext_getElem?
  intro n
  unfold owns at inside
  simp only [Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
  repeat' first | rfl | omega | split

structure Shape (b : Block) (root : Nat) (a d : String) (i l : Nat) : Prop where
  complete : b.storage ≠ .member
  whole : b.whole = none
  elems : b.elements = none
  pending : b.pending = none
  fields : b.fields = [⟨a,false,some ⟨root+1,0⟩,i⟩,⟨d,false,some ⟨root+2,0⟩,l⟩]

theorem release (shape : Shape b root a d i l)
    (header : m.blocks[root]? = some (some b))
    (first : m.blocks[root+1]? = some (some (ended (member root i t v))))
    (last : m.blocks[root+2]? = some (some (ended (member root l u w)))) :
    m.finishDestruction (.loc ⟨root,0⟩) = erase m root := by
  simp only [Memory.finishDestruction,header,ite_eq_right shape.complete]
  change Memory.mk (Memory.retire m.blocks.size m.blocks root) m.scopes = _
  have bound := (Array.getElem?_eq_some_iff.mp last).choose
  obtain ⟨fuel,size⟩ : ∃ fuel, m.blocks.size = fuel+1+1 := ⟨m.blocks.size-2,by omega⟩
  rw [size,Memory.retire,header]
  simp only [shape.whole,shape.elems,shape.pending,shape.fields]
  change Memory.mk (Memory.retire (fuel+1) (Memory.retire (fuel+1)
    (m.blocks.setIfInBounds root none) (root+1)) (root+2)) m.scopes = _
  have left : (m.blocks.setIfInBounds root none)[root+1]? =
      some (some (ended (member root i t v))) := by simp [first]
  have right : ((m.blocks.setIfInBounds root none).setIfInBounds (root+1) none)[root+2]? =
      some (some (ended (member root l u w))) := by simp [last]
  have leftErase : Memory.retire (fuel+1) (m.blocks.setIfInBounds root none) (root+1) =
      (m.blocks.setIfInBounds root none).setIfInBounds (root+1) none := by
    rw [Memory.retire,left]; rfl
  rw [leftErase]
  change Memory.mk (Memory.retire (fuel+1) ((m.blocks.setIfInBounds root none).setIfInBounds
    (root+1) none) (root+2)) m.scopes = _
  rw [Memory.retire,right]
  rfl

theorem teardown (shape : Shape b root a d i l)
    (header : m.blocks[root]? = some (some b))
    (first : m.blocks[root+1]? = some (some (member root i t v)))
    (last : m.blocks[root+2]? = some (some (member root l u w)))
    (st : Memory.scalarElement t = true) (su : Memory.scalarElement u = true) :
    To p (.live (.destroyMembers (.loc ⟨root,0⟩) :: k) vs m)
      (.live k vs (erase m root)) := by
  refine To.step (u := .live (.destroy "" (.loc ⟨root+2,0⟩) ::
    .destroy "" (.loc ⟨root+1,0⟩) :: .endObject (.loc ⟨root,0⟩) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc ⟨root,0⟩) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,header,shape.elems,shape.fields]
    simp [Memory.fieldActions,guard,List.filterMap_cons,last,first,member]
    rfl
  let mid := replace m (root+2) (ended (member root l u w))
  have old : mid.blocks[root+1]? = some (some (member root i t v)) := by simp [mid,replace,first]
  refine (destroy_member (a := ⟨root+2,0⟩) (by simp) last su).trans ?_
  refine (destroy_member (a := ⟨root+1,0⟩) (by simp) old st).trans ?_
  let out := replace mid (root+1) (ended (member root i t v))
  have hdr : out.blocks[root]? = some (some b) := by simp [out,mid,replace,header]
  have x : out.blocks[root+1]? = some (some (ended (member root i t v))) := by
    simp [out,replace,(Array.getElem?_eq_some_iff.mp old).choose]
  have y : out.blocks[root+2]? = some (some (ended (member root l u w))) := by
    simp [out,mid,replace,(Array.getElem?_eq_some_iff.mp last).choose]
  refine Segment.one ?_ rfl
  change [State.live k vs (out.finishDestruction (.loc ⟨root,0⟩))] = _
  rw [release shape hdr x y]
  unfold out mid
  rw [erased (by simp [owns]),erased (by simp [owns])]

end Theseus.Library.TwoFields
