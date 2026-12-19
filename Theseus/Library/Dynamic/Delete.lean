import Theseus.Library.Dynamic.Storage

/-! Match the scalar and array forms of delete at the allocation base.
A null pointer requires no allocation. A zero-length array still has a
non-null allocation at its one-past pointer and must be released. -/

namespace Theseus.Library.Dynamic
open Logic Logic.Indexed

variable {m start : Memory} {j n : Nat} {b : Block} {arr : Bool} {t : Ty}
  {i : Info} {p : Program} {e : Expr} {k : Code} {vs : Stack}

private theorem checks (a : Allocation m j b (.dynamic arr) t n) (plain : Plain b) :
    m.free arr (.ptr ⟨j,0⟩) = .ok (released m j) ∧
    (if arr then m.deletingArray (.ptr ⟨j,0⟩) = .ok none
     else m.deleting (.ptr ⟨j,0⟩) = .ok none) := by
  -- Reduce the private target check at a base pointer. Each use of this
  -- local expression below is a definitional equality with the machine.
  let base : Addr := ⟨j,0⟩
  let target : Checked (Option (Addr × Block)) := do
    if base == .null then return none
    let block ← m.storageAt base
    if block.phase == .destroying then throw (.ub "destructor already running")
    if block.phase != .live || block.storage != .dynamic arr then
      throw (.ub "mismatched or invalid delete")
    return some (base,block)
  have ok : target = .ok (some (base,b)) := by
    have nz : (base == Addr.null) = false := by
      change (j == 0 && true) = false
      simp [a.nz]
    have present : m.storageAt base = .ok b := by
      simp [Memory.storageAt,base,a.nz,a.present]
    simp only [target,nz,present,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Bool.false_eq_true,↓reduceIte,plain.live,a.storage]
    cases arr <;> rfl
  constructor
  · change (do
      let some (d,c) ← target | return m
      if c.destructor.isSome then throw (.unsupported "record requires destructor dispatch")
      return m.expire d.block : Checked Memory) = _
    simp [ok,Bind.bind,Except.bind,Pure.pure,Except.pure,plain.destructor,
      base,plain.expire a.present]
  · cases arr
    · change (do
        let some (d,c) ← target | return none
        return c.destructor.map (fun name => (name,Value.loc d)) :
          Checked (Option (String × Value))) = _
      simp [ok,Bind.bind,Except.bind,Pure.pure,Except.pure,plain.destructor]
    · change (do
        let some (d,c) ← target | return none
        return if c.elements.isSome then some (.loc d) else none : Checked (Option Value)) = _
      simp [ok,Bind.bind,Except.bind,Pure.pure,Except.pure,plain.elements]

private theorem pointer (a : Allocation m j b (.dynamic false) t 1) (plain : Plain b) :
    deletionPointer p m (.ptr ⟨j,0⟩) = .ok (.ptr ⟨j,0⟩) := by
  have el : m.element ⟨j,0⟩ = .ok b := by
    simp [Memory.element,Memory.storageAt,a.nz,a.present,a.extent]
  have receiver : m.receiver (.ptr ⟨j,0⟩) = .ok (⟨j,0⟩,b) := by
    simp only [Memory.receiver,Memory.deref,Memory.recordAt,el,plain.elements,
      plain.live,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have sub : m.isBaseSubobject (.ptr ⟨j,0⟩) = .ok false := by
    simp [Memory.isBaseSubobject,receiver,plain.root,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have nz : (Value.ptr ⟨j,0⟩ == Value.ptr .null) = false := by
    change (j == 0 && true) = false
    simp [a.nz]
  simp only [deletionPointer,sub,nz,Bool.false_eq_true,↓reduceIte]
  rfl

/-- The physical release check uses allocation extent and kind.
A plain block has no pending object or nested destructor activity. -/
theorem free_typed (a : Allocation m j b (.dynamic arr) t n) (plain : Plain b)
    (single : arr = false → n = 1) :
    To p (.live (.free i arr :: k) (.ptr ⟨j,0⟩ :: vs) m)
      (.live k (.unit :: vs) (released m j)) := by
  obtain ⟨ok,deleting⟩ := checks a plain
  refine Segment.one ?_ rfl
  change [deallocate p i arr k (.ptr ⟨j,0⟩ :: vs) m] = _
  cases arr
  · specialize single rfl
    subst n
    change m.deleting (.ptr ⟨j,0⟩) = .ok none at deleting
    simp [deallocate,pop,pointer a plain,deleting,ok,checked,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
  · change m.deletingArray (.ptr ⟨j,0⟩) = .ok none at deleting
    simp [deallocate,pop,deleting,ok,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem free (a : Allocation m j b (.dynamic arr) .int n) (plain : Plain b)
    (single : arr = false → n = 1) :
    To p (.live (.free i arr :: k) (.ptr ⟨j,0⟩ :: vs) m)
      (.live k (.unit :: vs) (released m j)) :=
  free_typed a plain single

theorem delete (ptr : Eval p e start (.ptr ⟨j,0⟩) m)
    (a : Allocation m j b (.dynamic arr) .int n) (plain : Plain b)
    (single : arr = false → n = 1) :
    Eval p (.deleteObj i arr e) start .unit (released m j) := by
  intro k vs
  exact To.step rfl rfl ((ptr _ _).trans (free a plain single))

theorem delete_null (ptr : Eval p e start (.ptr .null) m) :
    Eval p (.deleteObj i arr e) start .unit m := by
  intro k vs
  refine To.step (u := .live (.eval e :: .free i arr :: k) vs start) rfl rfl ?_
  refine (ptr _ _).trans (Segment.one ?_ rfl)
  cases arr <;> rfl

end Theseus.Library.Dynamic
