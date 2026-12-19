import Theseus.Library.Search.RangeInit
import Theseus.Library.LocalDestroy
import Theseus.Library.Padding

/-! Reverse destruction of key, last and first in the public Range<T>
aggregate. Release all four blocks, including when the search left
additional expired storage. -/
namespace Theseus.Library.Search.RangeSite
open Logic

variable (f : RangeSite) (d : Template) (r : Request) (n : Nat)

def entry := Method.padded (f.after d r) n
def stopping := OneField.replace (f.entry d r n) f.bs.size (f.header d .destroying)
def remove (m : Memory) (u : Field) :=
  OneField.replace m (f.addr u).block (OneField.ended (f.live d r u))
def keyDone := f.remove d r (f.stopping d r n) .key
def lastDone := f.remove d r (f.keyDone d r n) .last
def allDone := f.remove d r (f.lastDone d r n) .first
def released : Memory :=
  ⟨Object.holes f.bs (4+n),(f.site d).scheduled :: f.rest⟩

theorem current : (f.entry d r n).blocks[f.bs.size]? = some (some (f.header d .live)) := by
  refine (Object.holes_at (by rw [size]; omega : f.bs.size < (f.after d r).blocks.size) n).trans ?_
  exact f.headerAt _ _ _ _

theorem active :
    (f.stopping d r n).blocks[f.bs.size]? = some (some (f.header d .destroying)) := by
  have bound := (Array.getElem?_eq_some_iff.mp (current f d r n)).choose
  simp [stopping,OneField.replace,bound]

theorem present (u : Field) :
    (f.stopping d r n).blocks[(f.addr u).block]? = some (some (f.live d r u)) := by
  have bound := (Array.getElem?_eq_some_iff.mp (ready f d r u)).choose
  have ne : f.bs.size ≠ (f.addr u).block := by cases u <;> simp [addr,Field.number]
  simp only [stopping,OneField.replace,Array.getElem?_setIfInBounds_ne ne]
  exact (Object.holes_at bound n).trans (ready f d r u)

theorem done :
    (f.allDone d r n).blocks[f.bs.size]? = some (some (f.header d .destroying)) := by
  simp [allDone,lastDone,keyDone,remove,OneField.replace,addr,Field.number,active]

def holes (q : Memory) :=
  (((q.blocks.setIfInBounds f.bs.size none).setIfInBounds (f.bs.size+1) none).setIfInBounds
    (f.bs.size+2) none).setIfInBounds (f.bs.size+3) none

private theorem release (m : Memory)
    (root : m.blocks[f.bs.size]? = some (some (f.header d .destroying)))
    (sz : f.bs.size + 4 ≤ m.blocks.size)
    (a : (m.blocks.setIfInBounds f.bs.size none)[f.bs.size+1]? =
      some (some (OneField.ended (f.live d r .first))))
    (l : ((m.blocks.setIfInBounds f.bs.size none).setIfInBounds (f.bs.size+1) none)[f.bs.size+2]? =
      some (some (OneField.ended (f.live d r .last))))
    (t : (((m.blocks.setIfInBounds f.bs.size none).setIfInBounds (f.bs.size+1) none).setIfInBounds
      (f.bs.size+2) none)[f.bs.size+3]? = some (some (OneField.ended (f.live d r .key)))) :
    m.finishDestruction (.loc f.loc) = ⟨f.holes m,m.scopes⟩ := by
  let b := m.blocks.setIfInBounds f.bs.size none
  let c := b.setIfInBounds (f.bs.size+1) none
  let e := c.setIfInBounds (f.bs.size+2) none
  simp only [Memory.finishDestruction,loc,root]
  change Memory.mk (Memory.retire m.blocks.size m.blocks f.bs.size) m.scopes = _
  obtain ⟨fuel,eq,bound⟩ : ∃ fuel, m.blocks.size = fuel+1 ∧ fuel > 0 :=
    ⟨m.blocks.size-1,by omega,by omega⟩
  rw [eq,Memory.retire,root]
  change Memory.mk (Memory.retire fuel
    (Memory.retire fuel (Memory.retire fuel b (f.bs.size+1)) (f.bs.size+2)) (f.bs.size+3)) m.scopes = _
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt bound)
  conv => lhs; arg 1; arg 2; arg 2; rw [Memory.retire]
  rw [a]
  change Memory.mk (Memory.retire (z+1) (Memory.retire (z+1) c (f.bs.size+2)) (f.bs.size+3)) m.scopes = _
  conv => lhs; arg 1; arg 2; rw [Memory.retire]
  rw [l]
  change Memory.mk (Memory.retire (z+1) e (f.bs.size+3)) m.scopes = _
  rw [Memory.retire,t]
  rfl

private theorem clear :
    (f.allDone d r n).finishDestruction (.loc f.loc) = f.released d n := by
  let m := f.allDone d r n
  let b := m.blocks.setIfInBounds f.bs.size none
  let c := b.setIfInBounds (f.bs.size+1) none
  let e := c.setIfInBounds (f.bs.size+2) none
  have size : m.blocks.size = f.bs.size + 4 + n := by
    simp [m,allDone,lastDone,keyDone,remove,OneField.replace,stopping,entry,Method.padded_size,size]
  have a : b[f.bs.size+1]? = some (some (OneField.ended (f.live d r .first))) := by
    have bound : f.bs.size+1 < (f.lastDone d r n).blocks.size := by
      simp only [m,allDone,remove,OneField.replace,Array.size_setIfInBounds] at size
      omega
    simp [b,m,allDone,remove,OneField.replace,addr,Field.number,bound]
  have l : c[f.bs.size+2]? = some (some (OneField.ended (f.live d r .last))) := by
    have bound : f.bs.size+2 < (f.keyDone d r n).blocks.size := by
      simp only [m,allDone,lastDone,remove,OneField.replace,Array.size_setIfInBounds] at size
      omega
    simp [c,b,m,allDone,lastDone,remove,OneField.replace,addr,Field.number,bound]
  have t : e[f.bs.size+3]? = some (some (OneField.ended (f.live d r .key))) := by
    have bound : f.bs.size+3 < (f.stopping d r n).blocks.size := by
      simp only [m,allDone,lastDone,keyDone,remove,OneField.replace,Array.size_setIfInBounds] at size
      omega
    simp [e,c,b,m,allDone,lastDone,keyDone,remove,OneField.replace,addr,Field.number,bound]
  refine (release f d r m (done _ _ _ _) (by omega) a l t).trans ?_
  simp only [holes,m,allDone,lastDone,keyDone,remove,OneField.replace,stopping,entry,
    Method.padded,after,blocks,addr,Field.number,released]
  simp (disch := simp <;> omega) only [LocalRetire.set_holes]
  simp (disch := omega) [Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  have join : Method.padded (Method.padded ⟨f.bs,[]⟩ 4) n =
      Method.padded ⟨f.bs,[]⟩ (4+n) := Method.padded_add
  exact congrArg Memory.blocks join

variable {f d r n} {p : Program} {k : Code} {vs : Stack}

theorem cleanup (nz : f.bs.size ≠ 0) :
    To p (.live (.destroy "" (.loc f.loc) :: k) vs (f.entry d r n))
      (.live k vs (f.released d n)) := by
  refine (LocalAggregate.destroy (a := f.loc) nz rfl rfl (current f d r n) rfl rfl rfl).trans ?_
  let remaining := Instr.endObject (.loc f.loc) :: k
  let first := Instr.destroy "" (.loc (f.addr .first)) :: remaining
  let last := Instr.destroy "" (.loc (f.addr .last)) :: first
  refine To.step (u := .live (.destroy "" (.loc (f.addr .key)) :: last) vs (f.stopping d r n)) ?_ rfl ?_
  · change [State.live (memberCode (.loc f.loc) (f.stopping d r n) ++ k) vs (f.stopping d r n)] = _
    simp only [memberCode,Memory.memberActions,loc,active,header,binding,Memory.fieldActions,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.filterMap_cons,List.filterMap_nil,
      Bind.bind,Option.bind,Pure.pure,present]
    rfl
  have nonzero : ∀ u, (f.addr u).block ≠ 0 := by intro u; cases u <;> simp [addr,Field.number]
  refine (OneField.destroy_member (nonzero .key) (present f d r n .key) (Field.scalar _ _)).trans ?_
  have tail : (f.keyDone d r n).blocks[(f.addr .last).block]? = some (some (f.live d r .last)) := by
    have ne : (f.addr .key).block ≠ (f.addr .last).block := by simp [addr,Field.number]
    simp [keyDone,remove,OneField.replace,ne,present]
  refine (OneField.destroy_member (nonzero .last) tail (Field.scalar _ _)).trans ?_
  have head : (f.lastDone d r n).blocks[(f.addr .first).block]? = some (some (f.live d r .first)) := by
    have a : (f.addr .key).block ≠ (f.addr .first).block := by simp [addr,Field.number]
    have b : (f.addr .last).block ≠ (f.addr .first).block := by simp [addr,Field.number]
    simp [lastDone,keyDone,remove,OneField.replace,a,b,present]
  refine (OneField.destroy_member (nonzero .first) head (Field.scalar _ _)).trans ?_
  rw [← clear f d r n]
  exact Segment.one rfl rfl

end Theseus.Library.Search.RangeSite
