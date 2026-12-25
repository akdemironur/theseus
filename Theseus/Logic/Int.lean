import Theseus.Logic.Contracts

namespace Theseus.Logic

variable {m : Memory} {a : Addr} {b : Block} {n : Int}

theorem HasInt.element (h : HasInt m a b n) : m.element a = .ok b := by
  simp [Memory.element, Memory.storageAt, h.nz, h.present, h.idx, h.size]

theorem HasInt.load (h : HasInt m a b n) : m.load (.loc a) = .ok (.num n) := by
  simp [Memory.load, h.element, Memory.accessFault, Memory.cellPhase, h.scalar, h.live,
    h.idx, h.cells]

theorem HasInt.modifiable (h : HasInt m a b n) : m.modifiable (.loc a) = .ok () := by
  simp [Memory.modifiable, h.runtime]; rfl

theorem HasInt.write (h : HasInt m a b n) (z : Int) :
    m.write (.loc a) (.num z) = .ok (putInt m a b z) := by
  simp [Memory.write, h.element, Memory.accessFault, Memory.cellPhase, h.scalar, h.live,
    h.idx, putInt]

theorem HasInt.bound (h : HasInt m a b n) : a.block < m.blocks.size :=
  Array.getElem?_eq_some_iff.mp h.present |>.choose

theorem HasInt.put (h : HasInt m a b n) (z : Int) :
    HasInt (putInt m a b z) a {b with cells := b.cells.insert 0 (.num z)} z := by
  refine ⟨h.nz,h.idx,?_,h.ty,h.size,h.live,h.scalar,?_,h.runtime⟩
  · simp [putInt, Array.setIfInBounds, h.bound]
  · simp

theorem HasInt.put_current (h : HasInt m a b n)
    (shape : b.cells = (∅ : Std.TreeMap Nat Value).insert 0 (.num n)) : putInt m a b n = m := by
  have same : b.cells.insert 0 (.num n) = b.cells := by rw [shape]; rfl
  obtain ⟨lt, get⟩ := Array.getElem?_eq_some_iff.mp h.present
  simp [putInt, same, Array.setIfInBounds, lt, ← get]

theorem arithmetic_int (h : Fits n) : arithmetic .int n = .ok (.num n) := by
  have mod : Ty.int.modulus = 4294967296 := rfl
  have sign : Ty.int.signed = true := rfl
  unfold Fits at h
  have lo : ¬ n < -2147483648 := by omega
  have hi : ¬ n ≥ 2147483648 := by omega
  by_cases hn : 0 ≤ n
  · simp [arithmetic, convert, mod, sign, show (Ty.int == Ty.bool) = false by rfl, Int.emod_eq_of_lt hn (show n < 4294967296 by omega),
      lo, hi]
  · have neg : n % 4294967296 = n + 4294967296 := by
      omega
    simp [arithmetic, convert, mod, sign, show (Ty.int == Ty.bool) = false by rfl, lo, hi, neg, show n + 4294967296 ≥ 2147483648 by omega]

end Theseus.Logic
