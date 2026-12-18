import Theseus.LifetimeBuild

/-! Selecting the next child's destination in its caller's frame.
The parent's receiver is live throughout initialization of the child. -/

namespace Theseus.Lifetime

private theorem field_kind {n : String} (plain : ordinary n = true) :
    baseKind (field n) = none := by
  have ne (s : String) (no : ¬ s.toList <+: n.toList) : n ≠ s ++ n := by
    intro eq
    apply no
    exact ⟨n.toList, String.toList_append.symm.trans (congrArg String.toList eq.symm)⟩
  simp [ordinary] at plain
  simp [baseKind, field, ne "base:" plain.1, ne "virtual:" plain.2]

/-- The head of the reserved suffix is the destination chosen by the
actual initializer. This step preserves the caller's queue. -/
theorem child_start {p : Program} {n child : String} {cost off left sub : Nat}
    {allow : Bool} {ns : List String} {r : Request p n cost} {tail : List Member} {k : Code}
    (c : Cursor r allow (child :: ns) (sub + left))
    (rest : c.rest = slot child c.i off :: tail)
    (here : c.m.blocks[c.i]? = some (some (freshBlock r.a child off))) (clear : Clear k)
    (next : Site c.m child ⟨c.i,0⟩ (freshBlock r.a child off) (thisScope c.j) r.outer
        (.initField (info child) none (field child) :: k) →
      Clear (.initField (info child) none (field child) :: k) →
      Safe p false (c.kids ++ r.q)
        (.live (.eval (make child) :: .initField (info child) none (field child) :: k) [] c.m)) :
    Safe p false (c.kids ++ r.q) (.live (.exec (init child) :: k) [] c.m) := by
  have nz : r.a.block ≠ 0 := Nat.ne_zero_of_lt r.later
  have active := c.active
  have lookup := fieldOwner_this active.scopes rfl (Nat.ne_zero_of_lt active.earlier)
    active.ptr nz active.present (by rw [active.index, active.size]; decide) active.plain
  have fields : c.b.fields = c.first ++ slot child c.i off :: tail := by
    rw [c.shape, rest]
    rfl
  have selected := select_slot active.present nz active.index active.size active.phase
    active.plain (find_slot fields c.unique)
  have plain := field_kind (c.plain child (.head _))
  have zero : c.m.preZeroed (.loc r.a) = .ok false := by
    simp [Memory.preZeroed, Memory.element, Memory.storageAt, nz, active.present, active.index,
      active.size, active.zero, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have site : Site c.m child ⟨c.i,0⟩ (freshBlock r.a child off) (thisScope c.j) r.outer
      (.initField (info child) none (field child) :: k) := by
    refine ⟨active.scopes, .inl rfl, here, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      .child here rfl c.early active.chain, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [baseDestination, plain]
    · simp [inheritedZero, field, lookup, zero, Bind.bind, Except.bind]
    · simp [recordDestination, field, lookup, selected, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
  refine .silent c.world.protect .fieldInit rfl rfl ?_
  simp only [setupField, plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine .silent c.world.protect (.evalField (.direct (by simp [make]))) rfl rfl ?_
  exact next site (clear.cons (by simp))

end Theseus.Lifetime
