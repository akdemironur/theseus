/-! A bounded validation oracle for instrumented lifetime traces. The expected
word is independent input. These theorems neither predict the word from a
C++ program nor certify the instrumentation or a cleanup implementation. -/

namespace Theseus.TraceCheck

inductive Kind where
  | enter | complete | fail | destroy
  deriving DecidableEq, Repr

/-- Codes shared with the generated scalar checks. -/
def Kind.code : Kind → Nat
  | .enter => 0
  | .complete => 1
  | .fail => 2
  | .destroy => 3

theorem Kind.code_iff (a b : Kind) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> decide

/-- A slot identifies storage within this test. Reuse of a slot starts a
new generation. Neither field alone identifies the observed lifetime. -/
structure Event where
  kind : Kind
  slot : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure State where
  index : Nat := 0
  mismatch : Bool := false
  overflow : Bool := false
  deriving DecidableEq, Repr

/-- Check before indexing. Nothing past the expected length can advance
the cursor or restore a previously failed comparison. -/
def step (expected : List Event) (s : State) (e : Event) : State :=
  if h : s.index < expected.length then
    {s with index := s.index + 1, mismatch := s.mismatch || decide (e ≠ expected[s.index])}
  else {s with overflow := true}

def feed (expected : List Event) (s : State) (actual : List Event) : State :=
  actual.foldl (step expected) s

def finish (expected : List Event) (s : State) : Bool :=
  !s.mismatch && !s.overflow && s.index == expected.length

def check (expected actual : List Event) : Bool :=
  finish expected (feed expected {} actual)

variable {expected : List Event} {s : State}

theorem feed_append (expected : List Event) (s : State) (xs ys : List Event) :
    feed expected s (xs ++ ys) = feed expected (feed expected s xs) ys :=
  List.foldl_append

/-- Cursor saturation and exact characterization of overflow, including
when the input arrives in multiple chunks. -/
theorem feed_bound (h : s.index ≤ expected.length) (xs : List Event) :
    (feed expected s xs).index = min expected.length (s.index + xs.length) ∧
    ((feed expected s xs).overflow = true ↔
      s.overflow = true ∨ expected.length < s.index + xs.length) := by
  induction xs generalizing s with
  | nil => simp [feed, Nat.min_eq_right h, Nat.not_lt.mpr h]
  | cons e xs ih =>
    change (feed expected (step expected s e) xs).index = _ ∧
      ((feed expected (step expected s e) xs).overflow = true ↔ _)
    have bound : (step expected s e).index ≤ expected.length := by
      unfold step
      split <;> simp <;> omega
    rw [(ih bound).1, (ih bound).2]
    unfold step
    split
    · simp [Nat.add_comm, Nat.add_left_comm]
    · have full : s.index = expected.length := by omega
      simp [full]

theorem mismatch_sticky (expected : List Event) (h : s.mismatch = true) (xs : List Event) :
    (feed expected s xs).mismatch = true := by
  induction xs generalizing s with
  | nil => exact h
  | cons e xs ih =>
    apply ih (s := step expected s e)
    unfold step
    split <;> simp [h]

/-- The independent specification of a valid continuation is the exact
remaining suffix. No length-only test can discharge this equivalence. -/
theorem finish_feed_iff (h : s.index ≤ expected.length) (xs : List Event) :
    finish expected (feed expected s xs) = true ↔
      s.mismatch = false ∧ s.overflow = false ∧ xs = expected.drop s.index := by
  induction xs generalizing s with
  | nil =>
    have empty : [] = expected.drop s.index ↔ s.index = expected.length := by
      rw [eq_comm, List.drop_eq_nil_iff]
      omega
    simp [feed, finish, empty, and_assoc]
  | cons e xs ih =>
    change finish expected (feed expected (step expected s e) xs) = true ↔ _
    by_cases hi : s.index < expected.length
    · have bound : (step expected s e).index ≤ expected.length := by
        simpa [step, hi] using Nat.succ_le_of_lt hi
      rw [ih bound, List.drop_eq_getElem_cons hi]
      simp only [step, dite_eq_left hi, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        Ne, Decidable.not_not, List.cons.injEq, and_assoc, and_left_comm, and_comm]
    · have bound : (step expected s e).index ≤ expected.length := by simpa [step, hi] using h
      rw [ih bound, List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]
      simp [step, hi]

theorem check_iff (expected actual : List Event) :
    check expected actual = true ↔ actual = expected := by
  simpa [check] using finish_feed_iff (expected := expected) (s := {}) (Nat.zero_le _) actual

/-- While the event source is still running, an error-free state only
guarantees a prefix. In particular, a missing destructor is conclusive
only once the observation has ended. -/
def clean (s : State) : Bool := !s.mismatch && !s.overflow

theorem clean_iff (expected actual : List Event) :
    clean (feed expected {} actual) = true ↔ actual <+: expected := by
  have bound : (feed expected {} actual).index ≤ expected.length := by
    rw [(feed_bound (s := {}) (expected := expected) (Nat.zero_le _) actual).1]
    exact Nat.min_le_left _ _
  have suffix (ys : List Event) : actual ++ ys = expected ↔
      clean (feed expected {} actual) = true ∧
      ys = expected.drop (feed expected {} actual).index := by
    rw [← check_iff, check, feed_append, finish_feed_iff bound]
    simp [clean, and_assoc]
  exact ⟨fun h => ⟨_, (suffix _).mpr ⟨h, rfl⟩⟩,
    fun ⟨ys, hy⟩ => ((suffix ys).mp hy).1⟩

theorem permanent_rejection_iff (expected actual : List Event) :
    (∀ rest, check expected (actual ++ rest) = false) ↔
      clean (feed expected {} actual) = false := by
  simp only [Bool.eq_false_iff, ne_eq, check_iff, clean_iff, List.IsPrefix, not_exists]

/-- Scalar form of the instrumentation, with separate columns for
kind, object slot and generation. The guard also handles an empty table.
The trusted emitter checks that the logical length fits a signed int. -/
def columnStep (table : List Event) (state : State) (ev : Event) : State :=
  let i := state.index
  if h : i < table.length then
    let kinds := table.map (fun t => t.kind.code)
    let slots := table.map Event.slot
    let generations := table.map Event.generation
    let differs := ev.kind.code ≠ kinds[i]'(by simpa [kinds]) ∨
      ev.slot ≠ slots[i]'(by simpa [slots]) ∨ ev.generation ≠ generations[i]'(by simpa [generations])
    {state with index := i + 1, mismatch := state.mismatch || decide differs}
  else {state with overflow := true}

theorem columnStep_eq (table : List Event) (state : State) (ev : Event) :
    columnStep table state ev = step table state ev := by
  unfold columnStep step
  by_cases h : state.index < table.length
  · simp only [h, dite_true, List.getElem_map, ne_eq, Kind.code_iff]
    generalize table[state.index] = wanted
    cases ev
    cases wanted
    simp [Event.mk.injEq] <;> grind
  · simp [h]

theorem columns_iff (table actual : List Event) :
    finish table (actual.foldl (columnStep table) {}) = true ↔ actual = table := by
  rw [show columnStep table = step table from funext fun s => funext (columnStep_eq table s)]
  exact check_iff table actual

theorem reject_iff (expected actual : List Event) :
    check expected actual = false ↔ actual ≠ expected := by
  exact Bool.eq_false_iff.trans (not_congr (check_iff expected actual))

theorem extra_suffix (xs : List Event) (e : Event) (ys : List Event) :
    check xs (xs ++ e :: ys) = false := by
  rw [reject_iff]
  intro eq
  have := congrArg List.length eq
  simp at this

variable (pre post : List Event) (slot gen : Nat)

theorem missing_destroy :
    check (pre ++ ⟨.destroy, slot, gen⟩ :: post) (pre ++ post) = false := by
  rw [reject_iff]
  intro eq
  have := congrArg List.length (List.append_cancel_left eq)
  simp at this

theorem duplicate_destroy :
    check (pre ++ ⟨.destroy, slot, gen⟩ :: post)
      (pre ++ ⟨.destroy, slot, gen⟩ :: ⟨.destroy, slot, gen⟩ :: post) = false := by
  rw [reject_iff]
  intro eq
  have := congrArg List.length (List.append_cancel_left eq)
  simp at this

/-- Changing a single event is detected even when the word has the right
length and every event after the change is correct. -/
theorem wrong_event {wanted got : Event} (hne : got ≠ wanted) :
    check (pre ++ wanted :: post) (pre ++ got :: post) = false := by
  rw [reject_iff]
  exact fun eq => hne (List.cons.inj (List.append_cancel_left eq)).1

theorem reversed_destroy {a b ga gb : Nat} (hne : (a, ga) ≠ (b, gb)) :
    check (pre ++ ⟨.destroy, a, ga⟩ :: ⟨.destroy, b, gb⟩ :: post)
      (pre ++ ⟨.destroy, b, gb⟩ :: ⟨.destroy, a, ga⟩ :: post) = false := by
  rw [reject_iff]
  intro eq
  have first := (List.cons.inj (List.append_cancel_left eq)).1
  exact hne (congrArg (fun e => (e.slot, e.generation)) first.symm)

/-- Even replacing the expected cleanup with a failed object's destructor
    (so the total event count is unchanged) is observable. -/
theorem incomplete_destroy {a b ga gb : Nat} (hne : (a, ga) ≠ (b, gb)) :
    let attempts : List Event := [⟨.enter, a, ga⟩, ⟨.complete, a, ga⟩, ⟨.enter, b, gb⟩, ⟨.fail, b, gb⟩]
    check ((pre ++ attempts) ++ ⟨.destroy, a, ga⟩ :: post)
      ((pre ++ attempts) ++ ⟨.destroy, b, gb⟩ :: post) = false := by
  apply wrong_event
  intro eq
  exact hne (congrArg (fun e => (e.slot, e.generation)) eq.symm)

/-- Compare the recorded generation, including when the storage slot is
    identical. The language rules for choosing an eligible lifetime are
    outside this validation theorem. -/
theorem stale_destroy {old current : Nat} (h : old < current) :
    check (pre ++ ⟨.destroy, slot, current⟩ :: post)
      (pre ++ ⟨.destroy, slot, old⟩ :: post) = false := by
  apply wrong_event
  exact fun eq => (Nat.ne_of_lt h) (congrArg Event.generation eq)

end Theseus.TraceCheck
