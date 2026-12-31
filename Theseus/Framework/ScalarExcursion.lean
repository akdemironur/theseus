import Theseus.Framework.ScalarExtrema

/-! Ordered differences between readings. The opening reading is an
    eligible start. A singleton interval contributes zero, including
    when there are no further readings. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

/-- For a fixed endpoint, the best start is a prefix minimum for a rise
    and a prefix maximum for a drop. -/
private structure Direction (op score : Int → Int → Int) : Prop where
  same : ∀ x, score x x = 0
  best : ∀ (ys : List Int) (key last : Int),
    ys.foldl op key ∈ key :: ys ∧
    ∀ first ∈ key :: ys, score last first ≤ score last (ys.foldl op key)

private theorem rising : Direction min (fun last first => last - first) := by
  refine ⟨by intros; omega, ?_⟩
  intro ys key last
  have h := headMin_spec (key :: ys) (by simp)
  simp only [List.headD_cons, List.foldl_cons, Int.min_self] at h
  refine ⟨h.1, ?_⟩
  intro first mem
  have := h.2 first mem
  omega

private theorem falling : Direction max (fun last first => first - last) := by
  refine ⟨by intros; omega, ?_⟩
  intro ys key last
  have h := headMax_spec (key :: ys) (by simp)
  simp only [List.headD_cons, List.foldl_cons, Int.max_self] at h
  refine ⟨h.1, ?_⟩
  intro first mem
  have := h.2 first mem
  omega

private def changes (op score : Int → Int → Int) (xs : List Int) (key : Int) :=
  List.zipWith score xs (xs.scanl op key).tail

variable {op score : Int → Int → Int}

/-- The initial zero places each change at the index of its endpoint in
    the full list of readings. Its start cannot be after that endpoint. -/
private theorem bestAt (d : Direction op score) (xs : List Int) (key : Int)
    (i : Nat) (hi : i < (0 :: changes op score xs key).length) :
    let ys := (key :: xs).take (i+1)
    ∃ first ∈ ys, (0 :: changes op score xs key)[i] = score (ys.getLastD 0) first ∧
      ∀ start ∈ ys, score (ys.getLastD 0) start ≤ (0 :: changes op score xs key)[i] := by
  rw [List.take_succ_cons]
  have best := d.best (xs.take i) key ((key :: xs.take i).getLastD 0)
  have eq : (0 :: changes op score xs key)[i] =
      score ((key :: xs.take i).getLastD 0) ((xs.take i).foldl op key) := by
    cases i with
    | zero => exact (d.same key).symm
    | succ i =>
      have inside : i < xs.length := by simpa [changes] using hi
      simp only [changes, List.getElem_cons_succ, List.getElem_zipWith, List.getElem_tail,
        List.getElem_scanl, List.getLastD_cons]
      rw [List.take_succ_eq_append_getElem inside, List.getLastD_concat]
  exact ⟨_, best.1, eq, by rw [eq]; exact best.2⟩

private theorem lastPoint (pre mid : List Int) (h : mid ≠ []) :
    (pre ++ mid).getLastD 0 = mid.getLastD 0 := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

private theorem peak (ys : List Int) :
    ys.foldl max 0 ∈ 0 :: ys ∧ ∀ z ∈ 0 :: ys, z ≤ ys.foldl max 0 := by
  simpa only [List.headD_cons, List.foldl_cons, Int.max_self] using headMax_spec (0 :: ys) (by simp)

private theorem excursion (d : Direction op score) (xs : List Int) (key : Int) :
    (∃ pre mid post : List Int, key :: xs = pre ++ mid ++ post ∧ mid ≠ [] ∧
      (changes op score xs key).foldl max 0 = score (mid.getLastD 0) (mid.headD 0)) ∧
    ∀ pre mid post : List Int, key :: xs = pre ++ mid ++ post → mid ≠ [] →
      score (mid.getLastD 0) (mid.headD 0) ≤ (changes op score xs key).foldl max 0 := by
  obtain ⟨attained, bound⟩ := peak (changes op score xs key)
  constructor
  · obtain ⟨i, hi, eq⟩ := List.getElem_of_mem attained
    obtain ⟨first, mem, value, _⟩ := bestAt d xs key i hi
    obtain ⟨pre, rest, split, _⟩ := List.eq_append_cons_of_mem mem
    refine ⟨pre, first :: rest, (key :: xs).drop (i+1), ?_, by simp, ?_⟩
    · rw [← split, List.take_append_drop]
    · rw [split, lastPoint _ _ (by simp)] at value
      exact eq.symm.trans value
  · intro pre mid post split h
    let i := (pre ++ mid).length - 1
    have pos : 0 < (pre ++ mid).length := List.length_pos_iff.mpr (by simp [h])
    have size : i + 1 = (pre ++ mid).length := Nat.sub_add_cancel pos
    have hi : i < (0 :: changes op score xs key).length := by
      have n := congrArg List.length split
      simp only [changes, List.length_cons, List.length_zipWith, List.length_tail,
        List.length_scanl, Nat.add_sub_cancel, Nat.min_self]
      rw [List.length_cons, List.length_append] at n
      omega
    have prefixEq : (key :: xs).take (i+1) = pre ++ mid := by
      rw [size, split, List.take_append_length]
    obtain ⟨_, _, _, best⟩ := bestAt d xs key i hi
    rw [prefixEq, lastPoint _ _ h] at best
    have mem : mid.headD 0 ∈ mid := by
      cases mid with
      | nil => contradiction
      | cons => exact List.mem_cons_self
    exact Int.le_trans (best _ (List.mem_append_right pre mem)) (bound _ (List.getElem_mem hi))

theorem rise_spec (xs : List Int) (key : Int) :
    (∃ pre mid post : List Int, key :: xs = pre ++ mid ++ post ∧ mid ≠ [] ∧
      (List.zipWith (fun x low => x - low) xs (xs.scanl min key).tail).foldl max 0 =
        mid.getLastD 0 - mid.headD 0) ∧
    ∀ pre mid post : List Int, key :: xs = pre ++ mid ++ post → mid ≠ [] →
      mid.getLastD 0 - mid.headD 0 ≤
        (List.zipWith (fun x low => x - low) xs (xs.scanl min key).tail).foldl max 0 :=
  excursion rising xs key

theorem drop_spec (xs : List Int) (key : Int) :
    (∃ pre mid post : List Int, key :: xs = pre ++ mid ++ post ∧ mid ≠ [] ∧
      (List.zipWith (fun x high => high - x) xs (xs.scanl max key).tail).foldl max 0 =
        mid.headD 0 - mid.getLastD 0) ∧
    ∀ pre mid post : List Int, key :: xs = pre ++ mid ++ post → mid ≠ [] →
      mid.headD 0 - mid.getLastD 0 ≤
        (List.zipWith (fun x high => high - x) xs (xs.scanl max key).tail).foldl max 0 :=
  excursion falling xs key

/-- Using the current reading as its own start gives zero. No selected
    difference can underflow, so the largest one determines safety. -/
private theorem excursionSafe (d : Direction op score) (xs : List Int) (key : Int) :
    (∀ z ∈ changes op score xs key, Fits z) ↔
    (changes op score xs key).foldl max 0 ≤ 2147483647 := by
  constructor
  · intro safe
    exact (foldMaxFits _ _ (by unfold Fits; decide) safe).2
  · intro top z hz
    have mem := List.mem_cons_of_mem 0 hz
    refine ⟨?_, Int.le_trans ((peak _).2 z mem) top⟩
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
    obtain ⟨_, _, _, best⟩ := bestAt d xs key i hi
    rw [List.take_succ_cons, List.getLastD_cons, eq] at best
    have nonneg := best _ List.getLastD_mem_cons
    rw [d.same] at nonneg
    omega

theorem riseSafe_iff (xs : List Int) (key : Int) :
    (∀ z ∈ List.zipWith (fun x low => x - low) xs (xs.scanl min key).tail, Fits z) ↔
    (List.zipWith (fun x low => x - low) xs (xs.scanl min key).tail).foldl max 0 ≤ 2147483647 :=
  excursionSafe rising xs key

theorem dropSafe_iff (xs : List Int) (key : Int) :
    (∀ z ∈ List.zipWith (fun x high => high - x) xs (xs.scanl max key).tail, Fits z) ↔
    (List.zipWith (fun x high => high - x) xs (xs.scanl max key).tail).foldl max 0 ≤ 2147483647 :=
  excursionSafe falling xs key

/-- Pair each reading with an extremum that already includes it.
    A new record contributes a zero move in that direction. -/
theorem excursionStep (xs : List Int) (key : Int) (pick gap : Int → Int → Int)
    {i : Nat} (h : i < xs.length) :
    (List.zipWith gap (xs.take (i+1)) ((xs.take (i+1)).scanl pick key).tail).foldl max 0 =
      max ((List.zipWith gap (xs.take i) ((xs.take i).scanl pick key).tail).foldl max 0)
        (gap xs[i] (pick ((xs.take i).foldl pick key) xs[i])) := by
  rw [List.take_succ_eq_append_getElem h, List.scanl_append,
    List.tail_append_of_ne_nil List.scanl_ne_nil, List.zipWith_append (by simp), List.foldl_append]
  rfl

/-- Only the ordered difference is bounded. A large movement in the
    other direction may be skipped by the branch that sets a new record. -/
theorem excursionFits (xs : List Int) (key : Int) (pick gap : Int → Int → Int)
    (safe : ∀ z ∈ List.zipWith gap xs (xs.scanl pick key).tail, Logic.Fits z)
    {i : Nat} (h : i < xs.length) :
    Logic.Fits (gap xs[i] (pick ((xs.take i).foldl pick key) xs[i])) := by
  have j : i < (List.zipWith gap xs (xs.scanl pick key).tail).length := by simpa
  have bound := safe _ (List.getElem_mem j)
  rw [List.getElem_zipWith, List.getElem_tail, List.getElem_scanl, foldStep _ _ _ h] at bound
  exact bound

theorem excursionNonneg (zs : List Int) : 0 ≤ zs.foldl max 0 := by
  apply List.foldlRecOn
  · exact Int.le_refl 0
  · intros; omega

end Theseus.Framework.Buffer.Scalar
