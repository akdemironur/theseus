import Theseus.ReplacementLaws
import Theseus.Placement
import Theseus.Semantics

namespace Theseus

/-- CWG 2721. Every expression, including a load through the old
    address, starts in the gap between the two object lifetimes. -/
theorem placement_gap {m mid : Memory} {x : String}
    (reserve : m.changeScalar x .reuse = .ok (mid, a)) (p : Program)
    (mode : Policy) (i : Info) (e : Expr) (k : Code) (vs : Stack) :
    Step p mode (.live (.eval (.place i x (some e)) :: k) vs m)
      (.live (.eval e :: .commitPlacement i x a :: k) vs mid) ∧
    mid.liveScalar? x = none ∧ mid.load (.loc a) = .error (.ub "object outside its lifetime") := by
  have gap := Memory.changeScalar_gap reserve .unit
  exact ⟨.place (.reserve (Memory.select_direct reserve)), gap.1, gap.2.2.1⟩

/-- [expr.new]/22.1, [basic.indet]/1–2. Vacuous initialization needs
    no expression evaluation. The published pointer already designates
    the new live generation. Reading it still requires a first write. -/
theorem placement_default {m mid : Memory} {x : String}
    (reserve : m.changeScalar x .reuse = .ok (mid, a)) (p : Program)
    (mode : Policy) (i : Info) (k : Code) (vs : Stack) :
    ∃ b out, Memory.IntSlot m x a b ∧
      Steps p mode 3 (.live (.eval (.place i x none) :: k) vs m)
        (.live k (.ptr a :: vs) out) ∧
      out.liveScalar? x = some (a, b.generation + 1) ∧ Memory.SlotFrame m out a ∧
      out.load (.loc a) = .error (.ub "read of indeterminate value") := by
  obtain ⟨b, out, slot, init, live, frame, _, read⟩ := Memory.default_replacement reserve
  exact ⟨b, out, slot, .cons (.placeDefault (.vacuous (Memory.select_direct reserve)))
    (.cons (.initLocal (.scalar (by simp) init)) (.cons .push .refl)), live, frame, read⟩

/-- [expr.new]/23. Only a successful store supplies the result pointer.
    No hypothesis constrains how the initializer produced its value. -/
theorem placement_publish {m out : Memory} (init : m.initScalar a v = .ok out)
    (p : Program) (mode : Policy) (i : Info) (x : String) (k : Code) (vs : Stack) :
    Steps p mode 3 (.live (.commitPlacement i x a :: k) (v :: vs) m)
      (.live k (.ptr a :: vs) out) :=
  .cons .commitPlacement (.cons (.initLocal (.scalar (by simp) init)) (.cons .push .refl))

/-- [expr.new]/25. No initializing store or result pointer on the
    exceptional path. Propagation resumes with the original exception. -/
theorem placement_unwind {m out : Memory} {x : String}
    (cancel : m.cancelPlacement x a = .ok out) (p : Program) (mode : Policy)
    (i : Info) (ex : ExceptionObject) (k : Code) (vs : Stack) :
    Steps p mode 2 (.live (.propagate ex :: .commitPlacement i x a :: k) vs m)
      (.live (.propagate ex :: k) vs out) :=
  .cons (.unwindCleanup (code := [.abortPlacement i x a]) (rest := k) rfl)
    (.cons (.abortPlacement (.cancel (Memory.cancelPlacement_iff.mpr cancel))) .refl)

/-- [dcl.init.ref]/2. Once bound, either name gives exactly the same
    transitions, including the canonical commit or cancellation target.
    The argument covers default placement and explicit initializers. -/
theorem Step.place_alias_iff {m : Memory} {name alias : String}
    (same : m.lookup name = m.lookup alias) :
    Step p mode (.live (.eval (.place i name init) :: k) vs m) t ↔
    Step p mode (.live (.eval (.place i alias init) :: k) vs m) t := by
  have eq : Placement i name k vs m init t ↔ Placement i alias k vs m init t := by
    rw [placement_iff, placement_iff]
    simp only [placementCode, Memory.changeSelected_alias same]
  cases init <;> constructor
  · intro h; cases h with | placeDefault step => exact .placeDefault (eq.mp step)
  · intro h; cases h with | placeDefault step => exact .placeDefault (eq.mpr step)
  · intro h; cases h with | place step => exact .place (eq.mp step)
  · intro h; cases h with | place step => exact .place (eq.mpr step)

theorem Step.endInt_alias_iff {m : Memory} {name alias : String}
    (same : m.lookup name = m.lookup alias) :
    Step p mode (.live (.eval (.endInt i name) :: k) vs m) t ↔
    Step p mode (.live (.eval (.endInt i alias) :: k) vs m) t := by
  have eq : ∀ result, Memory.SelectedTransition m name .destroy result ↔
      Memory.SelectedTransition m alias .destroy result := by
    intro result
    rw [Memory.selectedTransition_iff, Memory.selectedTransition_iff,
      Memory.changeSelected_alias same]
  constructor
  · intro h; cases h with | endInt step => exact .endInt ((eq _).mp step)
  · intro h; cases h with | endInt step => exact .endInt ((eq _).mpr step)

/-- A reserved generation at a fixed automatic storage coordinate. -/
structure PlacementSlot where
  name : String
  addr : Addr
  generation : Nat

def PlacementSlot.atPhase (slot : PlacementSlot) (m : Memory) (phase : Phase) : Prop :=
  ∃ b, Memory.IntSlot m slot.name slot.addr b ∧ b.phase = phase ∧ b.generation = slot.generation

theorem PlacementSlot.keep {slot : PlacementSlot} {m out : Memory}
    (h : slot.atPhase m phase) (scopes : out.scopes = m.scopes)
    (same : out.blocks[slot.addr.block]? = m.blocks[slot.addr.block]?) :
    slot.atPhase out phase := by
  obtain ⟨b, s, state, gen⟩ := h
  refine ⟨b, ⟨?_, ?_, s.nonnull, s.start, same.trans s.block, s.owner, s.kind,
    s.whole, s.scalar, s.direct, s.size, s.type⟩, state, gen⟩
  · simpa [Memory.inConstant, Memory.constantFloor, scopes] using s.runtime
  · simpa [Memory.lookup, scopes] using s.name

/-- A prefix of pending placements in exception search order. Intervening
    operand instructions are irrelevant. An intervening handler, destructor
    or scope exit that needs to run ends this prefix. -/
inductive PendingPlacements (ex : ExceptionObject) : Code → List PlacementSlot → Code → Prop where
  | done : PendingPlacements ex k [] k
  | next {slot : PlacementSlot} :
      nextUnwind ex k = .cleanup [.abortPlacement i slot.name slot.addr] rest →
      PendingPlacements ex rest slots tail →
      PendingPlacements ex k (slot :: slots) tail

/-- In the source shape `::new (&x) int(*::new (&y) int(e))`, a
    throw from e skips the pending indirection and its load. The
    cancellation order is y, then x. The suffix can contain a handler. -/
theorem PendingPlacements.nested (ex : ExceptionObject) (x y : PlacementSlot)
    (outer inner deref load : Info) (tail : Code) :
    PendingPlacements ex
      (.commitPlacement inner y.name y.addr :: .unary deref "*" false ::
       .cast load "LValueToRValue" :: .commitPlacement outer x.name x.addr :: tail)
      [y, x] tail :=
  .next (i := inner) (rest := .unary deref "*" false :: .cast load "LValueToRValue" ::
    .commitPlacement outer x.name x.addr :: tail) rfl
    (.next (i := outer) (rest := tail) rfl .done)

/-- [expr.new]/25. Each distinct pending slot requires two transitions.
    Cancellation ends exactly the reserved generations. It preserves the
    exception, stack, surrounding scopes and all storage outside the prefix. -/
theorem PendingPlacements.unwind {m : Memory} {slots : List PlacementSlot}
    (chain : PendingPlacements ex k slots tail)
    (unique : (slots.map (·.addr.block)).Nodup)
    (ready : ∀ s ∈ slots, s.atPhase m .reserved)
    (p : Program) (mode : Policy) (vs : Stack) :
    ∃ out, Steps p mode (2 * slots.length)
      (.live (.propagate ex :: k) vs m) (.live (.propagate ex :: tail) vs out) ∧
      out.scopes = m.scopes ∧
      (∀ s ∈ slots, s.atPhase out .ended) ∧
      ∀ j, j ∉ slots.map (·.addr.block) → out.blocks[j]? = m.blocks[j]? := by
  induction chain generalizing m with
  | done => exact ⟨m, .refl, rfl, by simp, fun _ _ => rfl⟩
  | @next k i rest slots tail slot scan _ ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    obtain ⟨b, slotInfo, state, gen⟩ := ready slot List.mem_cons_self
    obtain ⟨mid, cancel⟩ : ∃ mid, m.cancelPlacement slot.name slot.addr = .ok mid :=
      ⟨_, Memory.cancelPlacement_iff.mp (.cancel slotInfo state)⟩
    obtain ⟨before, after, old, newSlot, frame, _, ended, sameGen, _⟩ :=
      Memory.cancelPlacement_spec cancel
    have eq : b = before := by
      have h := slotInfo.block.symm.trans old.block
      exact Option.some.inj (Option.some.inj h)
    subst before
    have head : slot.atPhase mid .ended := ⟨after, newSlot, ended, sameGen.trans gen⟩
    have others : ∀ s ∈ slots, s.atPhase mid .reserved := by
      intro s hs
      apply PlacementSlot.keep (ready s (List.mem_cons_of_mem _ hs)) frame.scopes
      exact frame.other _ fun same => unique.1 (List.mem_map.mpr ⟨s, hs, same⟩)
    obtain ⟨out, steps, scopes, retired, keep⟩ := ih unique.2 others
    refine ⟨out, ?_, scopes.trans frame.scopes, ?_, ?_⟩
    · rw [List.length_cons, Nat.mul_succ]
      exact .cons (.unwindCleanup scan)
        (.cons (.abortPlacement (.cancel (Memory.cancelPlacement_iff.mpr cancel))) steps)
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact PlacementSlot.keep head scopes (keep _ unique.1)
      · exact retired s hs
    · intro j hj
      simp only [List.map_cons, List.mem_cons, not_or] at hj
      exact (keep _ hj.2).trans (frame.other _ hj.1)

end Theseus
