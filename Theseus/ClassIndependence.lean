import Theseus.ClassAlias

namespace Theseus.Memory

/-- [basic.life]/8. Two lifetime updates that can each run in the
    original store can run in either order with the same resulting
    store. The checked complete objects must be distinct. Their ordinary
    fields are then disjoint by ClassSlot.coordinate. This concerns
    lifetime operations, not the effects of arbitrary user functions. -/
theorem ClassTransition.commute {m first second : Memory} {x y : ClassKey}
    {id name id' name' : String}
    (sx : ClassSlot p m id name x) (sy : ClassSlot p m id' name' y)
    (distinct : x.addr.block ≠ y.addr.block)
    (left : ClassTransition m x op (.ok first))
    (right : ClassTransition m y op' (.ok second)) :
    ∃ out, ClassTransition first y op' (.ok out) ∧
      ClassTransition second x op (.ok out) ∧
      ClassSlot p out id name x ∧ ClassSlot p out id' name' y ∧ out.scopes = m.scopes := by
  have dx := right.other_slot sy sx distinct
  have dy := left.other_slot sx sy distinct.symm
  have lx := left.slot sx
  have ry := right.slot sy
  have keepLeft := left
  have keepRight := right
  cases left with
  | @change a _ ha readyA imgA =>
    cases right with
    | @change b _ hb readyB imgB =>
      have ha' := (keepRight.other_class sy sx distinct ha (.inl rfl)).trans ha
      have hb' := (keepLeft.other_class sx sy distinct.symm hb (.inl rfl)).trans hb
      let out := first.editClass y b op'
      have afterA : ClassImage first out y b op' := (classImage_iff hb').mpr rfl
      have stepB : ClassTransition first y op' (.ok out) := .change hb' readyB afterA
      have scopes := afterA.scopes.trans imgA.scopes
      have afterB : ClassImage second out x a op := by
        refine ⟨scopes.trans imgB.scopes.symm, ?_, ?_, ?_⟩
        · exact (stepB.other_class dy lx distinct imgA.root (.inl rfl)).trans imgA.root
        · intro j ne owned
          have same := keepRight.other_class sy sx distinct ha (.inr owned)
          have field := (ownsField_classRoot x a op j).trans owned
          rw [stepB.other_class dy lx distinct imgA.root (.inr field), imgA.members j ne owned, same]
        · intro j ne outside
          have same := imgA.other j ne outside
          by_cases root : j = y.addr.block
          · subst j; exact afterA.root.trans imgB.root.symm
          cases member : ownsField b j with
          | true => rw [afterA.members j root member, imgB.members j root member, same]
          | false => rw [afterA.other j root member, imgB.other j root member, same]
      have stepA : ClassTransition second x op (.ok out) := .change ha' readyA afterB
      exact ⟨out, stepB, stepA, stepA.slot dx, stepB.slot dy, scopes⟩

/-- An invalid phase on a separate checked slot cannot be repaired by
    changing this object's lifetime. The same diagnostic remains due. -/
theorem ClassTransition.other_failure {m out : Memory} {x y : ClassKey}
    {id name id' name' : String}
    (sx : ClassSlot p m id name x) (sy : ClassSlot p m id' name' y)
    (distinct : x.addr.block ≠ y.addr.block)
    (left : ClassTransition m x op (.ok out))
    (failed : ClassTransition m y op' (.error f)) :
    ClassSlot p out id' name' y ∧ ClassTransition out y op' (.error f) := by
  refine ⟨left.other_slot sx sy distinct.symm, ?_⟩
  cases failed with
  | invalid bad =>
    have root : ∃ b, m.blocks[y.addr.block]? = some (some b) := by
      cases sy with
      | localSlot _ hb => exact ⟨_, hb⟩
    obtain ⟨_, hb⟩ := root
    have same := left.other_class sx sy distinct.symm hb (.inl rfl)
    exact .invalid fun b lookup => bad b (same.symm.trans lookup)

/-- Success in just one order suffices. A rejected phase in the initial
    store would still have been rejected after the first operation. -/
theorem ClassTransition.swap {m mid out : Memory} {x y : ClassKey}
    {id name id' name' : String}
    (sx : ClassSlot p m id name x) (sy : ClassSlot p m id' name' y)
    (distinct : x.addr.block ≠ y.addr.block)
    (first : ClassTransition m x op (.ok mid))
    (next : ClassTransition mid y op' (.ok out)) :
    ∃ other, ClassTransition m y op' (.ok other) ∧ ClassTransition other x op (.ok out) := by
  have after := classTransition_iff.mp next
  cases hy : m.changeClass y op' with
  | error f =>
    have failed := (other_failure sx sy distinct first (classTransition_iff.mpr hy)).2
    rw [classTransition_iff.mp failed] at after
    contradiction
  | ok other =>
    have right := classTransition_iff.mpr hy
    obtain ⟨_, a, b, _⟩ := commute sx sy distinct first right
    rw [classTransition_iff.mp a] at after
    cases after
    exact ⟨other, right, b⟩

/-- A finite sequence of lifetime changes on one complete slot. Each
    change needs the canonical declaration and the checked storage shape.
    No constructor body, operand evaluation or field write is hidden here. -/
inductive ClassPath (p : Program) (key : ClassKey) : Memory → List ClassAction → Memory → Prop where
  | done : ClassPath p key m [] m
  | step : ClassSlot p m key.id key.name key → ClassTransition m key op (.ok mid) →
      ClassPath p key mid ops out → ClassPath p key m (op :: ops) out

/-- Execute only the checked lifetime primitives in a proposed path.
    This is a proof harness, separate from the C++ instruction stream. -/
def runClassPath (p : Program) (key : ClassKey) (m : Memory) :
    List ClassAction → Except Fault Memory
  | [] => .ok m
  | op :: ops => do
    unless m.classSlot? p key.id key.name = some key do
      throw (.unsupported "invalid class destination")
    let mid ← m.changeClass key op
    runClassPath p key mid ops

theorem classPath_iff :
    ClassPath p key m ops out ↔ runClassPath p key m ops = .ok out := by
  constructor
  · intro path
    induction path with
    | done => rfl
    | step slot move _ ih =>
      simp [runClassPath, classSlot_iff.mp slot, classTransition_iff.mp move,
        Bind.bind, Except.bind, ih]
  · induction ops generalizing m with
    | nil => simp only [runClassPath, Except.ok.injEq]; rintro rfl; exact .done
    | cons op ops ih =>
      by_cases target : m.classSlot? p key.id key.name = some key
      · cases move : m.changeClass key op with
        | error f => simp [runClassPath, target, move, Bind.bind, Except.bind]
        | ok mid =>
          simp only [runClassPath, target, ↓reduceIte, Bind.bind, Except.bind, move]
          exact fun h => .step (classSlot_iff.mpr target) (classTransition_iff.mpr move) (ih h)
      · simp [runClassPath, target, Bind.bind, Except.bind, throw]

private theorem ClassPath.slide {m mid out : Memory} {x y : ClassKey}
    (sx : ClassSlot p m x.id x.name x) (sy : ClassSlot p m y.id y.name y)
    (distinct : x.addr.block ≠ y.addr.block)
    (first : ClassTransition m x op (.ok mid)) (rest : ClassPath p y mid ops out) :
    ∃ other, ClassPath p y m ops other ∧ ClassTransition other x op (.ok out) ∧
      ClassSlot p other x.id x.name x := by
  induction rest generalizing m with
  | done => exact ⟨_, .done, first, sx⟩
  | step _ move _ ih =>
    obtain ⟨_, right, later⟩ := ClassTransition.swap sx sy distinct first move
    obtain ⟨_, path, last, slot⟩ :=
      ih (right.other_slot sy sx distinct) (right.slot sy) later
    exact ⟨_, .step sy right path, last, slot⟩

/-- Two successful paths on distinct complete slots can exchange order.
    This preserves the entire final store, including generations, pending
    destructor sites, reference bindings and all ordered scope exits. -/
theorem ClassPath.swap {m mid out : Memory} {x y : ClassKey}
    (sx : ClassSlot p m x.id x.name x) (sy : ClassSlot p m y.id y.name y)
    (distinct : x.addr.block ≠ y.addr.block)
    (left : ClassPath p x m xs mid) (right : ClassPath p y mid ys out) :
    ∃ other, ClassPath p y m ys other ∧ ClassPath p x other xs out := by
  induction left with
  | done => exact ⟨_, right, .done⟩
  | step _ move _ ih =>
    obtain ⟨_, path, last⟩ := ih (move.slot sx) (move.other_slot sx sy distinct.symm) right
    obtain ⟨_, before, after, slot⟩ := slide sx sy distinct move path
    exact ⟨_, before, .step slot after last⟩

theorem runClassPath_swap_iff {m out : Memory} {x y : ClassKey}
    (sx : ClassSlot p m x.id x.name x) (sy : ClassSlot p m y.id y.name y)
    (distinct : x.addr.block ≠ y.addr.block) :
    (∃ mid, runClassPath p x m xs = .ok mid ∧ runClassPath p y mid ys = .ok out) ↔
    (∃ mid, runClassPath p y m ys = .ok mid ∧ runClassPath p x mid xs = .ok out) := by
  simp only [← classPath_iff]
  constructor
  · rintro ⟨_, a, b⟩; exact ClassPath.swap sx sy distinct a b
  · rintro ⟨_, a, b⟩; exact ClassPath.swap sy sx distinct.symm a b

theorem ClassPath.other_slot {m out : Memory} {x y : ClassKey}
    (path : ClassPath p x m xs out) (sy : ClassSlot p m y.id y.name y)
    (distinct : x.addr.block ≠ y.addr.block) :
    ClassSlot p out y.id y.name y := by
  induction path with
  | done => exact sy
  | step sx move _ ih => exact ih (move.other_slot sx sy distinct.symm)

/-- Starting from a checked destination, the only failure is a phase
    violation. No sequence of successful operations loses the slot. -/
theorem runClassPath_error {m : Memory} {key : ClassKey}
    (slot : ClassSlot p m key.id key.name key)
    (failed : runClassPath p key m ops = .error f) :
    f = .unsupported "invalid class lifetime transition" := by
  induction ops generalizing m with
  | nil => contradiction
  | cons op ops ih =>
    cases move : m.changeClass key op with
    | ok mid =>
      have after := (classTransition_iff.mpr move).slot slot
      apply ih after
      simpa [runClassPath, classSlot_iff.mp slot, move, Bind.bind, Except.bind] using failed
    | error bad =>
      have rejected := classTransition_iff.mpr move
      cases rejected
      simp [runClassPath, classSlot_iff.mp slot, move, Bind.bind, Except.bind] at failed
      exact failed.symm

private theorem pair_ok {m out : Memory} {x y : ClassKey} :
    (runClassPath p x m xs >>= fun mid => runClassPath p y mid ys) = .ok out ↔
      ∃ mid, runClassPath p x m xs = .ok mid ∧ runClassPath p y mid ys = .ok out := by
  cases runClassPath p x m xs <;> simp [Bind.bind, Except.bind]

private theorem pair_error {m : Memory} {x y : ClassKey}
    (sx : ClassSlot p m x.id x.name x) (sy : ClassSlot p m y.id y.name y)
    (distinct : x.addr.block ≠ y.addr.block)
    (failed : (runClassPath p x m xs >>= fun mid => runClassPath p y mid ys) = .error f) :
    f = .unsupported "invalid class lifetime transition" := by
  cases start : runClassPath p x m xs with
  | error bad =>
    rw [start] at failed
    cases failed
    exact runClassPath_error sx start
  | ok mid =>
    rw [start] at failed
    exact runClassPath_error ((classPath_iff.mpr start).other_slot sy distinct) (ops := ys) failed

/-- Total executable equality, including the fault case. Validating both
    destinations first matters. A stale key could mask a phase violation.
    The primitive fault has no program location until a machine instruction
    attaches one, so this does not identify faults at different source sites. -/
theorem runClassPath_commute {m : Memory} {x y : ClassKey}
    (sx : ClassSlot p m x.id x.name x) (sy : ClassSlot p m y.id y.name y)
    (distinct : x.addr.block ≠ y.addr.block) (xs ys : List ClassAction) :
    (runClassPath p x m xs >>= fun mid => runClassPath p y mid ys) =
    (runClassPath p y m ys >>= fun mid => runClassPath p x mid xs) := by
  cases first : (runClassPath p x m xs >>= fun mid => runClassPath p y mid ys) with
  | ok out =>
    exact (pair_ok.mpr ((runClassPath_swap_iff sx sy distinct).mp (pair_ok.mp first))).symm
  | error f =>
    cases second : (runClassPath p y m ys >>= fun mid => runClassPath p x mid xs) with
    | ok out =>
      have success := pair_ok.mpr ((runClassPath_swap_iff sy sx distinct.symm).mp (pair_ok.mp second))
      rw [first] at success
      contradiction
    | error g =>
      rw [pair_error sx sy distinct first, pair_error sy sx distinct.symm second]

end Theseus.Memory
