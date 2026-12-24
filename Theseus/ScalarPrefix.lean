import Theseus.MemoryLaws
import Theseus.Semantics

namespace Theseus.Memory

variable {m : Memory} {a : Addr} {b : Block} {k : Nat} {v : Value}

/-- [basic.life]/1. One completed initializer advances precisely one
    lifetime. It preserves earlier reads, even faults from indeterminate
    values, and later in-bounds cells still reject ordinary access. -/
theorem initItem_advance {out : Memory} (nz : a.block ≠ 0)
    (present : m.blocks[a.block]? = some (some b)) (within : a.index < b.size)
    (building : b.phase = .constructing) (progress : b.scalarPrefix = some k)
    (h : m.initItem a v = .ok out) :
    a.index = k ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size ∧
    (∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∃ next, out.blocks[a.block]? = some (some next) ∧ next.phase = .constructing ∧
      next.size = b.size ∧ next.scalarPrefix = some (k+1) ∧ next.cells.getD k next.fill = v ∧
      (∀ i, i ≠ k → next.cells.getD i next.fill = b.cells.getD i b.fill) ∧
      (v ≠ .uninit → out.load (.loc a) = .ok v) ∧
      (∀ i, i < k → out.load (.loc ⟨a.block, i⟩) = m.load (.loc ⟨a.block, i⟩)) ∧
      ∀ i, k < i → i < b.size → ∀ w,
        out.load (.loc ⟨a.block, i⟩) = .error (.ub "array element outside its lifetime") ∧
        out.write (.loc ⟨a.block, i⟩) w = .error (.ub "array element outside its lifetime") := by
  have eq := (initItem_prefix_iff nz present within progress v).mp ⟨out, h⟩
  have value := load_initItem h
  rw [initItem_prefix nz present within progress, ite_eq_left eq] at h
  cases h
  let next := {b with scalarPrefix := some (k+1), cells := b.cells.insert k v}
  let done := {m with blocks := m.blocks.setIfInBounds a.block (some next)}
  have stored : done.blocks[a.block]? = some (some next) := by
    simp [done, (Array.getElem?_eq_some_iff.mp present).choose]
  have others (i : Nat) (ne : i ≠ k) : next.cells.getD i next.fill = b.cells.getD i b.fill := by
    simp [next, Std.TreeMap.getD_insert, Ne.symm ne]
  refine ⟨eq, rfl, by simp, fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj),
    next, stored, building, rfl, rfl, Std.TreeMap.getD_insert_self, others, value, ?_, ?_⟩
  · intro i hi
    have before : i < b.size := by omega
    have later : i < k+1 := by omega
    rw [load_prefix nz stored (k := k+1) rfl before later,
      load_prefix nz present progress before hi, others i (Nat.ne_of_lt hi)]
  · intro i future inside w
    exact scalar_before_lifetime (a := ⟨a.block, i⟩) (n := k+1) nz stored inside rfl future w

end Theseus.Memory

namespace Theseus

private theorem live_store (h : ScalarStore i a k m (v :: vs) t)
    (live : t = .live code stack out) :
    code = k ∧ stack = vs ∧ m.initItem a v = .ok out := by
  cases h with
  | done h => cases live; exact ⟨rfl, rfl, h⟩
  | @error _ f => cases f <;> contradiction

/-- A live successor consumes exactly the initializer value. No failed
    store can continue with the rest of the array plan. -/
theorem storeItem_live_iff {m out : Memory} :
    Step p mode (.live (.storeItem i a :: k) (v :: vs) m) (.live code stack out) ↔
      code = k ∧ stack = vs ∧ m.initItem a v = .ok out := by
  constructor
  · intro step
    cases step with
    | storeItem h => exact live_store h rfl
  · rintro ⟨rfl, rfl, h⟩
    exact .storeItem (.done h)

/-- An arbitrary initializer may have changed memory or the value stack.
    Given the block at the time of the store, an in-bounds continuation
    with a tracked prefix can proceed exactly at the next index. -/
theorem storeItem_progress_iff {a : Addr} {m : Memory} {b : Block}
    (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some n)
    (p : Program) (mode : Policy) (i : Info) (v : Value) (k : Code) (vs : Stack) :
    (∃ code stack out, Step p mode (.live (.storeItem i a :: k) (v :: vs) m)
      (.live code stack out)) ↔ a.index = n := by
  rw [← Memory.initItem_prefix_iff nz present within progress v]
  constructor
  · rintro ⟨_, _, out, step⟩
    exact ⟨out, (storeItem_live_iff.mp step).2.2⟩
  · rintro ⟨out, h⟩
    exact ⟨k, vs, out, .storeItem (.done h)⟩

end Theseus

namespace Theseus

/-- Row reservation for a matrix with a scalar or record leaf type.
    Relate successive stores independently of the instruction machine. -/
inductive BuiltRows (outer : Addr) : Nat → Nat → Memory → Memory → Prop where
  | done : BuiltRows outer j 0 m m
  | row : m.addRow outer j = .ok (m', child, .array t cols) →
      (∀ sub n, t ≠ .array sub n) →
      BuiltRows outer (j+1) n m' out → BuiltRows outer j (n+1) m out

/-- A rank-two object with n remaining rows needs exactly n row reservations
    and one completion step before its initializer can run. -/
theorem buildRows_steps (p : Program) (mode : Policy) (i : Info) (k : Code) (vs : Stack)
    (h : BuiltRows outer j n m out) :
    Steps p mode (n+1) (.live (.buildRows i outer j n :: k) vs m) (.live k vs out) := by
  induction h with
  | done => exact .cons .rowsReady .refl
  | @row t _ _ _ _ _ _ _ ha ht _ ih =>
    apply Steps.cons .buildRow
    cases t <;> try exact (ht _ _ rfl).elim
    all_goals
      simp only [buildRow, ha, Bind.bind, Except.bind]
      exact ih

/-- Default initialization allocates the rows, performs no scalar stores,
    and leaves completion of the owning array as the next instruction. -/
theorem defaultRows_steps (p : Program) (mode : Policy) (i : Info) (k : Code) (vs : Stack)
    (h : BuiltRows a 0 n m out) :
    Steps p mode (n+2) (.live (.startRows i a n none :: k) vs m)
      (.live (.arrayNext i (.loc a) 0 [] none :: k) vs out) :=
  .cons .defaultRows (buildRows_steps p mode i _ vs h)

/-- Elementwise scalar copy on memory alone. Each read observes the state
    left by the previous element. No control stack or execution fuel occurs
    in this relation. -/
inductive ScalarCopies (dst : Addr) (src : Value) : Nat → Nat → Memory → Memory → Prop where
  | done : ScalarCopies dst src j 0 m (m.markLive dst)
  | item : copySource m src j = .ok loc → m.load loc = .ok v →
      m.initItem {dst with index := j} v = .ok m' →
      ScalarCopies dst src (j+1) n m' out → ScalarCopies dst src j (n+1) m out

/-- A successful copy of n scalar elements takes exactly n item steps and
    a final transition to the continuation. It leaves the operand stack intact. -/
theorem scalarCopy_steps (p : Program) (mode : Policy) (i : Info) (k : Code) (vs : Stack)
    (h : ScalarCopies dst src j n m out) :
    Steps p mode (n+1) (.live (.copyNext i dst src j n none :: k) vs m) (.live k vs out) := by
  induction h with
  | done => exact .cons .copyScalarDone .refl
  | item hs hr hw _ ih =>
    apply Steps.cons .copyScalar
    simp only [copyScalar, hs, Bind.bind, Except.bind, hr, hw]
    exact ih

/-- The copy of a class element runs the selected constructor before
    committing that element to the destination's completed prefix. -/
theorem classCopy_pending (p : Program) (mode : Policy) (i : Info) (dst : Addr)
    (k : Code) (vs : Stack) (n : Nat) (ctor : String)
    (h : copySource m src j = .ok arg) :
    Step p mode (.live (.copyNext i dst src j (n+1) (some ctor) :: k) vs m)
      (.live (.construct i ctor [0] :: .attachElement i (.loc dst) ::
        .copyNext i dst src (j+1) n (some ctor) :: k) (arg :: vs) m) := by
  have hs := Step.copyClass (p := p) (mode := mode) (i := i) (dst := dst)
    (src := src) (j := j) (n := n) (ctor := ctor) (k := k) (vs := vs) (m := m)
  simp only [copyClass, h, Bind.bind, Except.bind] at hs
  exact hs

end Theseus
