import Theseus.Logic.IteratorRules
import Theseus.Library.Dynamic.Array
import Theseus.Library.Dynamic.Delete

/-! A fresh array can coexist with every view of an old one. Deleting
the old array invalidates all of its positions, including the old end.
This theorem concerns two actual machine operations, separately usable
around the copy into replacement storage. -/
namespace Theseus.Library.Search
open Logic Logic.Indexed Logic.Iter Theseus.Library.Dynamic

variable {m : Memory} {p q : Position} {b : Block} {xs : List Int} {n : Nat}
  {prog : Program} {e : Expr} {i ai di : Info} {es : List Expr}
  {k : Code} {vs : Stack}

def replacement (m : Memory) (n : Nat) : Owner := ⟨m.blocks.size,0,.int,n⟩

theorem dynamic_positions (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (positive : 0 < n) :
    Live (install m (array n xs)) (replacement m n) :=
  ⟨nz,positive,⟨_,installed m (array n xs),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rt⟩

theorem reallocate (span : Span m p q)
    (old : Allocation m p.owner.block b (.dynamic true) .int p.owner.size) (plain : Plain b)
    (type : i.ty = .ptr .int) (bound : Eval prog e m (.num n) m)
    (elem : ai.ty = .array .int n) (clauses : Clauses prog es xs)
    (space : xs.length ≤ n) (positive : 0 < n)
    (scope : Scoped m) (room : m.blocks.size < 2^31) (size : n < 2^32) :
    let fresh := install m (array n xs)
    let out := released fresh p.owner.block
    let newOwner := replacement m n
    Eval prog (.newObj i (some e) (some (.initList ai es))) m (.ptr (addr m)) fresh ∧
    Span fresh p q ∧
    (¬Span fresh p ⟨newOwner,n⟩) ∧
    To prog (.live (.free di true :: k) (.ptr (p.owner.addr 0) :: vs) fresh)
      (.live k (.unit :: vs) out) ∧
    (∀ j, ¬Iter.Valid out ⟨p.owner,j⟩) ∧
    Span out ⟨newOwner,0⟩ ⟨newOwner,n⟩ := by
  intro fresh out newOwner
  have before := span.firstValid.live
  have lt := before.bound
  have nz : m.blocks.size ≠ 0 := by omega
  have allocated := array_allocated space nz before.runtime
  have current := allocated.preserve _ b old.present
  have same : Live fresh p.owner :=
    before.transport (allocated.prior _ lt) allocated.runtime
  have new : Live fresh newOwner := dynamic_positions nz before.runtime positive
  have diff : p.owner.block ≠ newOwner.block := Nat.ne_of_lt lt
  refine ⟨new_array type bound elem clauses space scope nz room size,?_,?_,
    free_typed {old with present := current} plain (by intro eq; cases eq),?_,?_⟩
  · refine ⟨span.same,span.ordered,?_,span.lastValid.bound⟩
    rw [← span.same]
    exact same
  · exact Span.incompatible (fun eq => diff (congrArg Owner.block eq))
  · intro j pos
    exact Live.retired (released_at current) pos.live
  · exact (new.transport (released_other fresh (Ne.symm diff)) allocated.runtime).span
      (Nat.zero_le _) (Nat.le_refl _)

end Theseus.Library.Search
