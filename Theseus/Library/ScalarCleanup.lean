import Theseus.Library.ScalarFields
import Theseus.Library.DirectDestroy
import Theseus.Library.Reclaim

/-! After the scalar subobjects end, the machine retires the complete
object and exactly those member blocks. This uses the real recursive
retirement fuel and works for nonconsecutive member addresses. -/
namespace Theseus.Library.ScalarFields
open Logic OneField

abbrev Blocks := Array (Option Block)

def erase (bs : Blocks) (ids : List Nat) : Blocks :=
  ids.foldl (fun bs id => bs.setIfInBounds id none) bs

def visit (fuel : Nat) (bs : Blocks) (f : Member) :=
  match f.binding with
  | some a => if f.isRef then bs else Memory.retire fuel bs a.block
  | none => bs

variable {m mid : Memory} {root j : Nat} {b : Block} {p : Program} {k : Code} {vs : Stack}
  {xs : List Field} {f : Field} {bs : Blocks} {ids : List Nat}

theorem erase.cons : erase bs (j :: ids) = erase (bs.setIfInBounds j none) ids := rfl

@[simp] theorem erase.size : (erase bs ids).size = bs.size := by
  induction ids generalizing bs with
  | nil => rfl
  | cons j ids ih => rw [erase.cons,ih,Array.size_setIfInBounds]

theorem erase.other (outside : j ∉ ids) : (erase bs ids)[j]? = bs[j]? := by
  induction ids generalizing bs with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨ne,tail⟩ := not_or.mp (mt List.mem_cons.mpr outside)
    rw [erase.cons,ih tail,Array.getElem?_setIfInBounds_ne (Ne.symm ne)]

theorem erase.dead (inside : j ∈ ids) (lt : j < bs.size) : (erase bs ids)[j]? = some none := by
  induction ids generalizing bs with
  | nil => cases inside
  | cons i ids ih =>
    rw [erase.cons]
    by_cases tail : j ∈ ids
    · exact ih tail (by simpa using lt)
    · rw [erase.other tail,(List.mem_cons.mp inside).resolve_right tail]
      subst_vars
      simp_all

theorem fields (fuel : Nat) (unique : (locations xs).Nodup)
    (done : ∀ f ∈ xs, f.Ended bs root) :
    (xs.map Field.desc).foldl (visit (fuel+1)) bs = erase bs (locations xs) := by
  induction xs generalizing bs with
  | nil => rfl
  | cons f xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨t,v,h⟩ := done f (.head _)
    have one : visit (fuel+1) bs f.desc = bs.setIfInBounds f.block none := by
      change Memory.retire (fuel+1) bs f.block = _
      rw [Memory.retire,h]
      rfl
    rw [List.map_cons,List.foldl_cons,one,locations.cons,erase.cons]
    apply ih rest
    intro g hg
    have ne : f.block ≠ g.block := fun eq => fresh (List.mem_map.mpr ⟨g,hg,eq.symm⟩)
    obtain ⟨u,w,hit⟩ := done g (.tail _ hg)
    exact ⟨u,w,by simp [ne,hit]⟩

theorem finish (shape : Shape b xs) (hdr : mid.blocks[root]? = some (some b))
    (nz : root ≠ 0) (unique : (root :: locations xs).Nodup)
    (done : ∀ f ∈ xs, f.Ended mid.blocks root) :
    mid.finishDestruction (.loc ⟨root,0⟩) =
      ⟨erase mid.blocks (root :: locations xs),mid.scopes⟩ := by
  simp only [Memory.finishDestruction,hdr,ite_eq_right shape.complete]
  change Memory.mk (Memory.retire mid.blocks.size mid.blocks root) mid.scopes = _
  have bound := (Array.getElem?_eq_some_iff.mp hdr).choose
  obtain ⟨fuel,size⟩ : ∃ fuel, mid.blocks.size = fuel+1+1 := ⟨mid.blocks.size-2,by omega⟩
  rw [size,Memory.retire,hdr]
  simp only [shape.whole,shape.elems,shape.pending,shape.fields]
  obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
  refine congrArg (fun a => Memory.mk a mid.scopes) (fields (root := root) (bs :=
    mid.blocks.setIfInBounds root none) fuel rest ?_)
  intro g hg
  have ne : root ≠ g.block := fun eq => fresh (List.mem_map.mpr ⟨g,hg,eq.symm⟩)
  obtain ⟨u,w,hit⟩ := done g hg
  exact ⟨u,w,by simp [ne,hit]⟩

theorem teardown (shape : Shape b xs) (header : m.blocks[root]? = some (some b))
    (nz : root ≠ 0) (unique : (root :: locations xs).Nodup)
    (live : ∀ f ∈ xs, f.Live m root) (runtime : m.constantFloor = none) :
    ∃ out, To p (.live (.destroyMembers (.loc ⟨root,0⟩) :: k) vs m) (.live k vs out) ∧
      Reclaim m out 0 (· ∈ root :: locations xs) (· ∈ root :: locations xs) := by
  obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
  obtain ⟨mid,path,done⟩ := endMembers (p := p) (k := k) (vs := vs) shape header live rest
  have hdr := (done.same _ fresh).trans header
  let out : Memory := ⟨erase mid.blocks (root :: locations xs),mid.scopes⟩
  have size : out.blocks.size = m.blocks.size := erase.size.trans done.size
  have same (j : Nat) (outside : j ∉ root :: locations xs) : out.blocks[j]? = m.blocks[j]? :=
    (erase.other outside).trans (done.same _ (fun t => outside (.tail _ t)))
  have occupied (j : Nat) (inside : j ∈ root :: locations xs) :
      ∃ block, m.blocks[j]? = some (some block) := by
    rcases List.mem_cons.mp inside with rfl|tail
    · exact ⟨_,header⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp tail
    obtain ⟨_,_,_,_,hit⟩ := live f hf
    exact ⟨_,hit⟩
  refine ⟨out,path.trans (Segment.one ?_ rfl),done.scopes,?_,size,by omega,?_,?_,fun j _ => same j⟩
  · change [State.live k vs (mid.finishDestruction (.loc ⟨root,0⟩))] = _
    rw [finish shape hdr nz unique done.members]
  · simp only [Memory.constantFloor,out,done.scopes]
    exact runtime
  · intro j dead
    refine (same _ ?_).trans dead
    intro inside
    obtain ⟨_,hit⟩ := occupied j inside
    cases hit.symm.trans dead
  · intro j inside
    obtain ⟨_,hit⟩ := occupied j inside
    exact erase.dead inside (by rw [done.size]; exact (Array.getElem?_eq_some_iff.mp hit).choose)

end Theseus.Library.ScalarFields

namespace Theseus.Library.Method.Direct
open Logic

variable {m : Memory} {b : Block} {a : Addr} {cls : String} {W : Nat → Prop}
  {p : Program} {k : Code} {vs : Stack}

theorem during_change (h : Direct m a b cls) (own : W a.block) :
    Reclaim m (during m a b) 0 W (fun _ => False) := by
  have keep (j : Nat) (ne : a.block ≠ j) : (during m a b).blocks[j]? = m.blocks[j]? := by
    simp [during,OneField.replace,ne]
  have size : (during m a b).blocks.size = m.blocks.size := by simp [during,OneField.replace]
  refine ⟨rfl,h.runtime,size,by omega,?_,fun _ f => f.elim,?_⟩
  · intro j dead
    refine (keep _ ?_).trans dead
    rintro rfl
    cases h.present.symm.trans dead
  · intro j _ outside
    exact keep _ (fun eq => outside (eq ▸ own))

theorem begin_implicit (h : Direct m a b cls) (zero : a.index = 0)
    (live : b.phase = .live) (owed : b.owedAt = none) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live (.destroyMembers (.loc a) :: k) vs (during m a b)) := by
  have ok : m.implicitDestruction (.loc a) = .ok (during m a b) := by
    have storage : m.storageAt a = .ok b := by simp [Memory.storageAt,h.nz,h.present]
    have beginLife : m.beginDestruction (.loc a) = .ok (during m a b) := by
      simp only [Memory.beginDestruction,storage,Bind.bind,Except.bind,zero,live]
      rfl
    simp only [Memory.implicitDestruction,beginLife,storage,Bind.bind,Except.bind,h.ty,h.elems,live]
    rfl
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,h.present,owed]
  refine Segment.one ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,destroyObject,ok,valid]
  · simp [RollbackTrace.observe,h.present,h.destroying.present]

end Theseus.Library.Method.Direct
