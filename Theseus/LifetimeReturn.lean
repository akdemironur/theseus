import Theseus.LifetimeSite

/-! A returning constructor reaches publication. Propagation instead passes
its pending registration, expanding only the member obligations. In both
cases the only cell removed by the call frame is the receiver pointer. -/
namespace Theseus.Lifetime

variable {m : Memory} {p : Program} {g a : Addr} {b : Block} {n : String} {j : Nat}
  {s : Scope} {outer : List Scope} {k : Code} {q : Queue}

private theorem ctor_pop (w : World p g m q) (lt : g.block < j)
    (sc : m.scopes = s :: outer) (ptr : m.blocks[j]? = some (some (thisBlock n a)))
    (top : s = thisScope j ∨ ∃ i b, s = {thisScope j with owned := [i,j]} ∧
      m.blocks[i]? = some (some b) ∧ b.storage = .member)
    (sep : j ∉ ids q) :
    cleanupCode m = [.expire] ∧ World p g m.leave q ∧ m.leave.scopes = outer ∧
      m.leave.blocks.size = m.blocks.size ∧
      ∀ i, i ≠ j → m.leave.blocks[i]? = m.blocks[i]? := by
  have pop : m.leave = {blocks := m.blocks.setIfInBounds j none, scopes := outer} := by
    rcases top with rfl | ⟨i, c, rfl, present, kind⟩
    · exact leave_this sc rfl ptr
    · exact leave_this_member sc rfl ptr present kind
  have keep (i : Nat) (ne : i ≠ j) : m.leave.blocks[i]? = m.blocks[i]? := by
    simp [pop, Ne.symm ne]
  refine ⟨cleanup_empty sc ?_, ⟨?_, ?_, ?_, w.helperFn, ?_, w.apart,
      w.heap.clear ptr (by rw [pop]) (by simp [IsRecord, thisBlock])⟩,
    by rw [pop], by simp [pop], keep⟩
  · rcases top with rfl | ⟨_, _, rfl, _⟩ <;> rfl
  · obtain ⟨nz, ix, c, here, valid⟩ := w.shared
    exact ⟨nz, ix, c, (keep _ (Nat.ne_of_lt lt)).trans here, valid⟩
  · have lookup := w.lookup
    rw [Memory.lookup, sc] at lookup
    rw [Memory.lookup, pop]
    rcases top with rfl | ⟨_, _, rfl, _⟩ <;> exact lookup
  · have runtime := w.runtime
    rw [Memory.inConstant, Memory.constantFloor, sc] at runtime
    rw [Memory.inConstant, Memory.constantFloor, pop]
    rcases top with rfl | ⟨_, _, rfl, _⟩ <;> exact runtime
  · exact w.pending.preserve fun x mem =>
      (keep _ (fun eq => sep (eq ▸ mem_id mem))).trans (w.pending.get x mem)

theorem ctor_return (w : World p g m q) (lt : g.block < a.block)
    (active : Active m n a b j outer) (sep : j ∉ ids q)
    (next : ∀ out, World p g out q → out.scopes = outer → out.blocks.size = m.blocks.size →
      (∀ i, i ≠ j → out.blocks[i]? = m.blocks[i]?) →
      Safe p false q (.live (.register (dtor n) (.loc a) :: k) [] out)) :
    Safe p false q (.live (callTail n a k) [] m) := by
  have other : (ctor n == "main") = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    have wrong := congrArg String.toList eq
    simp only [ctor, String.toList_append] at wrong
    exact (by decide : 'C' ≠ 'm') (List.cons.inj
      (show 'C' :: '.' :: n.toList = ['m','a','i','n'] from wrong)).1
  obtain ⟨cleanup, world, scopes, size, keep⟩ :=
    ctor_pop w (Nat.lt_trans lt active.earlier) active.scopes active.ptr (.inl rfl) sep
  refine .silent w.protect .fall rfl rfl ?_
  rw [fallthrough, other]
  refine .silent w.protect .leave rfl rfl ?_
  rw [cleanup]
  refine .silent w.protect .expire rfl rfl ?_
  exact .silent world.protect .drop rfl rfl (next _ world scopes size keep)

theorem ctor_unwind {pre : Code} {ex : ExceptionObject} (w : World p g m q)
    (lt : g.block < j) (sc : m.scopes = s :: outer)
    (ptr : m.blocks[j]? = some (some (thisBlock n a)))
    (top : s = thisScope j ∨ ∃ i b, s = {thisScope j with owned := [i,j]} ∧
      m.blocks[i]? = some (some b) ∧ b.storage = .member)
    (skip : nextUnwind ex (pre ++ callTail n a k) =
      .cleanup [.leave] (.drop :: .register (dtor n) (.loc a) :: k))
    (sep : j ∉ ids q)
    (next : ∀ out, World p g out q → out.scopes = outer → out.blocks.size = m.blocks.size →
      (∀ i, i ≠ j → out.blocks[i]? = m.blocks[i]?) →
      Safe p true q (.live (.destroyMembers (.loc a) :: .propagate ex :: k) [] out)) :
    Safe p true q (.live (.propagate ex :: (pre ++ callTail n a k)) [] m) := by
  obtain ⟨cleanup, world, scopes, size, keep⟩ := ctor_pop w lt sc ptr top sep
  refine .silent w.protect (.unwindCleanup skip) rfl rfl ?_
  refine .silent w.protect .leave rfl rfl ?_
  rw [cleanup]
  refine .silent w.protect .expire rfl rfl ?_
  exact .silent world.protect
    (.unwindCleanup (code := [.destroyMembers (.loc a)]) (rest := k) rfl)
    rfl rfl (next _ world scopes size keep)

end Theseus.Lifetime
