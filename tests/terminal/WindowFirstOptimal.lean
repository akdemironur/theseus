import Theseus.Terminal.QueryExamples

/-! Lower bounds for distinguishing first full-window hits and prefix
    crossings. The proofs use the terminal's actual integer and overflow
    semantics, including null answers on excluded inputs. -/
namespace Theseus.Terminal.Query.WindowFirstOptimal

open QueryBridge (Crossing)

private def Constant (f : Crossing → Option Int) : Prop := ∃ z, ∀ p, f p = z

/-- Some first observation forces every accepting predicate to stop at zero. -/
private def Stops (f : Crossing → Option Int) (k : Int) : Prop :=
  ∃ s, ∀ p : Crossing, p.hit k s → f p = some 0

private def window (xs : List Int) (k : Int) (p : Crossing) :=
  (Operation.window (.first p)).answer xs k

private def fits (x : Int) : Bool := -2147483648 ≤ x && x ≤ 2147483647

private def Valid (xs : List Int) (k : Int) : Prop :=
  1 ≤ k ∧ k ≤ 2147483647 ∧ xs.length ≤ 2147483647 ∧ xs.all fits ∧ xs ≠ []

private def Classify (f : Crossing → Option Int) (valid : Prop) :=
  Constant f ∨ (Stops f 0 ∧ valid)

/-- Until the first full window, the scanner cannot take an eviction
    branch. Exhaustion or an arithmetic failure gives every comparison
    the same result. The first full window starts at index zero. -/
private theorem choice (xs : List Int) (k : Int) :
    Classify (window xs k) (Valid xs k) := by
  unfold window
  simp only [Operation.answer, WindowMode.answer?, WindowMode.indexed, ↓reduceIte]
  -- Reduce the scrutinee of the match on the actual scanner result.
  conv => arg 1; ext p; arg @2; whnf
  unfold Classify
  cases valid : (decide (1 ≤ k) && decide (k ≤ 2147483647) && decide (xs.length ≤ 2147483647) &&
      xs.all fun x => decide (-2147483648 ≤ x) && decide (x ≤ 2147483647)) with
  | false => left; exact ⟨none, fun _ => rfl⟩
  | true =>
    simp only [bind, pure]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    by_cases empty : xs = []
    · subst xs; left; exact ⟨some (-1), fun _ => rfl⟩
    obtain ⟨⟨⟨lo, hi⟩, size⟩, ok⟩ := valid
    apply Or.imp_right (fun h => ⟨h, lo, hi, size, ok, empty⟩)
    -- Generalize the remaining indexed cells and accumulator together.
    -- Only the strict bound on the next index matters for this induction.
    have positions : ∃ ys i, i < k.toNat ∧ xs.zipIdx = List.zipIdx ys i := ⟨xs, 0, by omega, rfl⟩
    generalize xs.zipIdx = zs at positions ⊢
    obtain ⟨ys, i, hi, rfl⟩ := positions
    generalize ((xs, (0 : Int), none) : List Int × Int × Option WindowWitness) = start
    obtain ⟨lag, total, best⟩ := start
    induction ys generalizing i total with
    | nil =>
      left
      cases best with
      | none => exact ⟨some (-1), fun _ => rfl⟩
      | some w => exact ⟨some w.start, fun _ => rfl⟩
    | cons x ys ih =>
      have lt : ¬ k.toNat ≤ i := by omega
      simp only [List.zipIdx_cons, List.forIn_cons, bind, pure, lt, ↓reduceIte]
      by_cases bad : (⟨i + 1 - k.toNat, i + 1, total + x⟩ : WindowWitness).overflow = true
      · simp only [bad, ↓reduceIte]
        left; exact ⟨none, fun _ => rfl⟩
      by_cases full : k.toNat ≤ i + 1
      · right
        refine ⟨total + x, fun p hit => ?_⟩
        have zero : i + 1 - k.toNat = 0 := by omega
        simp only [bad, full, hit, ↓reduceIte]
        rw [zero]; rfl
      · simp only [bad, full, ↓reduceIte]
        exact ih _ (by omega) (total + x)

private def running (xs : List Int) (k : Int) (p : Crossing) :=
  (Operation.crossing p).answer xs k

/-- On an admissible nonempty slice the first prefix is its first cell,
    which already fits the signed range. -/
private theorem running_stops (xs : List Int) (k : Int)
    (valid : Valid xs k) :
    Stops (running xs k) k := by
  obtain ⟨lo, hi, size, ok, ne⟩ := valid
  match xs with
  | [] => contradiction
  | x :: xs =>
    have key : fits k := by simp [fits]; omega
    simp only [List.all_cons, Bool.and_eq_true] at ok
    refine ⟨x, fun p hit => ?_⟩
    let sums := ((x :: xs).scanl (· + ·) (0 : Int)).tail
    let i := sums.findIdx (p.hit k)
    change (do
      guard (decide ((x :: xs).length ≤ 2147483647) && (k :: x :: xs).all fits)
      guard ((sums.take (i + 1)).all fits)
      some (if i < sums.length then (i : Int) else -1)) = _
    simp only [size, decide_true]
    cases xs <;> simp [sums, i, List.scanl_cons, List.findIdx_cons, hit, guard, key, ok]

private theorem stop_collision {f : Crossing → Option Int} (h : Stops f 0) :
    (f .ge = some 0 ∧ f .gt = some 0) ∨ (f .ge = some 0 ∧ f .le = some 0) ∨
    (f .le = some 0 ∧ f .lt = some 0) := by
  obtain ⟨s, stop⟩ := h
  rcases Int.lt_trichotomy 0 s with lt | eq | gt
  · left; constructor <;> apply stop <;> simp [Crossing.hit] <;> omega
  · right; left; constructor <;> apply stop <;> simp [Crossing.hit] <;> omega
  · right; right; constructor <;> apply stop <;> simp [Crossing.hit] <;> omega

private theorem duplicate (xs : List Int) (k : Int) :
    let f := window xs k
    f .ge = f .gt ∨ f .ge = f .le ∨ f .le = f .lt := by
  rcases choice xs k with ⟨z, all⟩ | ⟨stops, _⟩
  · simp [all]
  rcases stop_collision stops with ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ <;> simp [h, g]

theorem one_insufficient (xs : List Int) (k : Int) :
    ¬(windowFirsts.map (·.answer xs k)).Nodup := by
  have d := duplicate xs k
  unfold window at d
  rcases d with h | h | h <;> simp [windowFirsts, h]

/-- Two comparisons agree in direction, or neither is a tie. Thus one
    predicate accepts the first value in both calls. -/
private theorem shared {f g : Crossing → Option Int} {a b : Int}
    (hf : Stops f a) (hg : Stops g b) :
    ∃ op, f op = some 0 ∧ g op = some 0 := by
  obtain ⟨x, fx⟩ := hf
  obtain ⟨y, gy⟩ := hg
  by_cases high : a ≤ x ∧ b ≤ y
  · exact ⟨.ge, fx _ (by simp [Crossing.hit, high]), gy _ (by simp [Crossing.hit, high])⟩
  by_cases low : x ≤ a ∧ y ≤ b
  · exact ⟨.le, fx _ (by simp [Crossing.hit, low]), gy _ (by simp [Crossing.hit, low])⟩
  exact ⟨.ne, fx _ (by simp [Crossing.hit]; omega), gy _ (by simp [Crossing.hit]; omega)⟩

/-- The second probe can depend on the first answer, including a domain
    exclusion. If either window probe is constant, a pair of window searches
    still agrees. Otherwise a prefix search and a window search both give
    the answer sequence (0, 0). -/
theorem adaptive_two_insufficient (xs : List Int) (a : Int)
    (next : Option Int → List Int × Int) :
    ¬(keyedModes.map fun op =>
      let z := op.answer xs a
      (z, op.answer (next z).1 (next z).2)).Nodup := by
  intro distinct
  have sub : (crossings ++ windowFirsts).Sublist keyedModes := by
    unfold keyedModes
    exact List.Sublist.append (List.sublist_append_right _ _) (List.Sublist.refl _)
  have both := distinct.sublist (sub.map _)
  rw [List.map_append, List.nodup_append] at both
  have windowsDistinct := both.2.1
  rcases choice xs a with ⟨z, all⟩ | ⟨wx, vx⟩
  · have d := duplicate (next z).1 (next z).2
    unfold window at all d
    rcases d with h | h | h <;> simp [windowFirsts, all, h] at windowsDistinct
  let follow := next (some 0)
  rcases choice follow.1 follow.2 with ⟨z, all⟩ | ⟨wy, vy⟩
  · have pair := stop_collision wx
    unfold follow window at all
    unfold window at pair
    rcases pair with ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ <;> simp [windowFirsts, h, g, all] at windowsDistinct
  obtain ⟨w, hx, hy⟩ := shared wx wy
  obtain ⟨p, px, py⟩ := shared (running_stops xs a vx) (running_stops follow.1 follow.2 vy)
  have hw : Operation.window (.first w) ∈ windowFirsts := by cases w <;> simp [windowFirsts]
  have hp : Operation.crossing p ∈ crossings := by cases p <;> simp [crossings]
  unfold window at hx hy
  unfold running at px py
  apply both.2.2 (some 0, some 0) _ (some 0, some 0) _ rfl
  · exact List.mem_map.mpr ⟨_, hp, by dsimp; rw [px]; exact Prod.ext rfl py⟩
  · exact List.mem_map.mpr ⟨_, hw, by dsimp; rw [hx]; exact Prod.ext rfl hy⟩

theorem two_insufficient (xs ys : List Int) (a b : Int) :
    ¬(keyedModes.map fun op => (op.answer xs a, op.answer ys b)).Nodup :=
  adaptive_two_insufficient xs a (fun _ => (ys, b))

/-- Both lower bounds are attained by the batches offered by the CLI. -/
theorem batches_suffice :
    windowFirstInputs.length = 2 ∧ keyedInputs.length = 3 ∧
    (windowFirsts.map fun op => windowFirstInputs.map fun q => op.answer q.1 q.2).Nodup ∧
    (keyedModes.map fun op => keyedInputs.map fun q => op.answer q.1 q.2).Nodup := by
  decide +kernel

end Theseus.Terminal.Query.WindowFirstOptimal
