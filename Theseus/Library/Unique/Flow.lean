import Theseus.Library.Unique.Destroy
import Theseus.Library.Unique.Construct
import Theseus.Library.Unique.Apply

/-! Account for disposal by physical allocation identity at operation
boundaries. The start can be any live caller state, including the state
immediately after an acquisition or before a transfer. -/
namespace Theseus.Library.Unique

/-- All recorded disposals are in bounds and their blocks are absent.
Among old identities the recorded ones were live, and no other old
identity changes its status as a valid target. New assets may be added. -/
structure Flow (m out : Memory) (disposed : List Nat) : Prop where
  size : m.blocks.size ≤ out.blocks.size
  once : disposed.Nodup
  gone : ∀ j ∈ disposed, out.blocks[j]? = some none
  holes : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  old : ∀ j, j < m.blocks.size →
    (j ∈ disposed → Target m (some j)) ∧
    (Target out (some j) ↔ Target m (some j) ∧ j ∉ disposed)

variable {m mid out : Memory} {xs ys : List Nat} {s : Site} {q : Point} {j cost : Nat}
  {W : Nat → Prop} {V : View} {f : Fresh} {x : Int}

theorem Target.absent (h : Target m (some j)) (gone : m.blocks[j]? = some none) : False := by
  obtain ⟨_,a,_⟩ := h
  cases Option.some.inj (a.present.symm.trans gone)

theorem Target.iff_same (eq : out.blocks[j]? = m.blocks[j]?) :
    Target out (some j) ↔ Target m (some j) := by
  constructor
  · intro t
    exact t.transport (by intro i hi _; cases hi; exact eq.symm)
  · intro t
    exact t.transport (by intro i hi _; cases hi; exact eq)

theorem Flow.refl (m : Memory) : Flow m m [] :=
  ⟨Nat.le_refl _,by simp,by simp,fun _ h => h,by simp⟩

theorem Flow.trans (a : Flow m mid xs) (b : Flow mid out ys) : Flow m out (xs ++ ys) := by
  have disjoint : ∀ j ∈ xs, ∀ i ∈ ys, j ≠ i := by
    intro j hj i hi eq
    subst i
    have gone := a.gone _ hj
    have lt := (Array.getElem?_eq_some_iff.mp gone).choose
    exact ((b.old _ lt).1 hi).absent gone
  refine ⟨Nat.le_trans a.size b.size,List.nodup_append.mpr ⟨a.once,b.once,disjoint⟩,
    fun j h => (List.mem_append.mp h).elim (fun hj => b.holes j (a.gone _ hj)) (b.gone _),
    fun j h => b.holes j (a.holes j h),?_⟩
  intro j lt
  obtain ⟨first,one⟩ := a.old j lt
  obtain ⟨second,two⟩ := b.old j (Nat.lt_of_lt_of_le lt a.size)
  rw [List.mem_append,two,one]
  exact ⟨fun h => h.elim first (fun y => (one.mp (second y)).1),by simp [and_assoc]⟩

theorem Flow.exactly_once (a : Flow m out xs) (target : Target m (some j))
    (done : ¬ Target out (some j)) : xs.count j = 1 := by
  have mem : j ∈ xs := Classical.byContradiction
    (fun no => done ((a.old j target.bound).2.mpr ⟨target,no⟩))
  exact a.once.count_of_mem mem

theorem Flow.still_owned (a : Flow m out xs) (live : Target out (some j)) : j ∉ xs :=
  fun mem => live.absent (a.gone _ mem)

/-- A sequence can grow while preserving every old block. -/
theorem Flow.append (size : m.blocks.size ≤ out.blocks.size)
    (other : ∀ j : Nat, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    Flow m out [] :=
  ⟨size,by simp,by simp,fun j h => (other j (Array.getElem?_eq_some_iff.mp h).choose).trans h,
   fun j lt => by simpa using Target.iff_same (other j lt)⟩

theorem Fresh.flow (f : Fresh) : Flow f.before f.destination [] :=
  Flow.append (by simp [before,destination]) (fun _ lt => f.prior lt)

theorem allocated_flow (a : Dynamic.Allocated m out false 1 (some [x])) :
    Flow m out [] := Flow.append (by rw [a.size]; omega) a.prior

end Theseus.Library.Unique
