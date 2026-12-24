import Theseus.MemoryLaws

namespace Theseus.Memory

/-- N4861 [dcl.init]/7.3, [basic.life]/1, [basic.indet]/1–2. Default
    initialization of an automatic scalar starts its lifetime without
    supplying a value. The first store can use the original address and
    makes the value readable, without touching any older allocation. -/
theorem vacuousLocal {m mid : Memory} {x : Param} {a : Addr}
    (nonempty : 0 < m.blocks.size) (h : m.reserveLocal x = .ok (mid, a)) :
    ∃ out, mid.initScalar a .uninit = .ok out ∧
      out.lookup x.id = .ok (.loc a) ∧ out.phaseAt a.block = some .live ∧
      out.address (.loc a) = .ok (.ptr a) ∧
      out.load (.loc a) = .error (.ub "read of indeterminate value") ∧
      (∀ w, out.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
      (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
      ∀ v, v ≠ .uninit → ∃ written,
        out.write (.loc a) v = .ok written ∧ written.lookup x.id = .ok (.loc a) ∧
        written.phaseAt a.block = some .live ∧ written.address (.loc a) = .ok (.ptr a) ∧
        written.load (.loc a) = .ok v ∧
        ∀ j, j < m.blocks.size → written.blocks[j]? = m.blocks[j]? := by
  obtain ⟨fresh, _, named, _, addr, _⟩ := reserveLocal_spec nonempty h .uninit
  have nz : a.block ≠ 0 := by rw [fresh]; exact Nat.ne_of_gt nonempty
  have first : a.index = 0 := by rw [fresh]
  obtain ⟨b, block, size, single, direct, phase⟩ := reserveLocal_block h
  obtain ⟨out, init, stored⟩ := initScalar_ready block nz first size single phase .uninit
  obtain ⟨_, live, scopes, _, same, read, once, other⟩ := initScalar_uninit init
  have binding : out.lookup x.id = .ok (.loc a) := by
    simpa only [lookup, scopes] using named
  have older (j : Nat) (old : j < m.blocks.size) : j ≠ a.block := by
    rw [fresh]
    exact Nat.ne_of_lt old
  have preserve (j : Nat) (old : j < m.blocks.size) : out.blocks[j]? = m.blocks[j]? :=
    (other j (older j old)).trans (reserveLocal_preserves h old)
  refine ⟨out, init, binding, live, same.trans addr, read, once, preserve, ?_⟩
  intro v determinate
  obtain ⟨write, address⟩ := writeScalar_ready stored nz first size single direct rfl v
  refine ⟨_, write, binding, ?_, address, load_write write determinate, ?_⟩
  · have bound := (Array.getElem?_eq_some_iff.mp stored).choose
    simp [phaseAt, nz, bound]
  · intro j old
    rw [← preserve j old]
    exact Array.getElem?_setIfInBounds_ne (Ne.symm (older j old))

end Theseus.Memory
