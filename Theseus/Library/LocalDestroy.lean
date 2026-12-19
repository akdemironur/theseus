import Theseus.Library.LocalAggregate
import Theseus.Library.LocalRetire
import Theseus.Library.OneField

/-! Implicit destruction of a local aggregate. The top-level action changes
the phase to destroying. Scalar members are then destroyed in reverse
order and the root retires its subobjects. -/
namespace Theseus.Library
open Logic

variable {p : Program} {m : Memory} {b : Block} {a : Addr} {k : Code} {vs : Stack}
  {bs : Array (Option Block)} {s : OneField.Site} {t : Ty} {v : Value}
  {cls : String} {j n : Nat}

theorem LocalAggregate.destroy (nz : a.block ≠ 0) (base : a.index = 0) (owed : b.owedAt = none)
    (present : m.blocks[a.block]? = some (some b)) (ty : b.ty = some (.record cls))
    (live : b.phase = .live) (simple : b.elements = none) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live (.destroyMembers (.loc a) :: k) vs
        (OneField.replace m a.block {b with phase := .destroying})) := by
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,present,owed]
  have storage : m.storageAt a = .ok b := by simp [Memory.storageAt,nz,present]
  have ok : m.implicitDestruction (.loc a) =
      .ok (OneField.replace m a.block {b with phase := .destroying}) := by
    simp only [Memory.implicitDestruction,Memory.beginDestruction,storage,live,
      ty,simple,base,Bind.bind,Except.bind]
    rfl
  refine Segment.one ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp only [RollbackTrace.observe,present]
    split <;> rfl

theorem LocalRetire.set_holes (lt : j < bs.size) (v : Option Block) :
    (Object.holes bs n).setIfInBounds j v =
        Object.holes (bs.setIfInBounds j v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bound : j < (Object.holes bs n).size := by rw [Object.holes_size]; omega
    rw [Object.holes,Object.holes]
    simpa [Array.setIfInBounds,Array.set_push,bound,Nat.lt_succ_of_lt bound,lt] using
      congrArg (fun arr => arr.push none) ih

theorem OneField.automatic (nz : s.root ≠ 0) (before : s.root < s.member)
    (header : m.blocks[s.root]? = some (some (s.header .live)))
    (field : m.blocks[s.member]? = some (some (member s.root 0 t v)))
    (scalar : Memory.scalarElement t = true) :
    To p (.live (.destroy "" (.loc s.loc) :: k) vs m)
      (.live k vs (retired (ending m s) s t v)) := by
  have lt := (Array.getElem?_eq_some_iff.mp header).choose
  refine (LocalAggregate.destroy (a := s.loc) nz rfl rfl header rfl rfl rfl).trans ?_
  refine teardown (m := ending m s) before ?_ ?_ scalar
  · simp [ending,replace,lt]
  · simp [ending,replace,Nat.ne_of_lt before,field]

end Theseus.Library
