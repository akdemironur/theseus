import Theseus.Framework.ScalarLaws

/-! Signed prefix folds with selection or intermediate range proofs. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

theorem foldStep (xs : List Int) (op : Int → Int → Int) (seed : Int)
    {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).foldl op seed = op ((xs.take i).foldl op seed) xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl

/-- Every intermediate accumulator, including the seed and the final
    return, occurs in the scan in the same order as the C++ additions. -/
theorem foldPrefixFits (xs : List Int) (op : Int → Int → Int)
    (seed : Int) (safe : ∀ z ∈ xs.scanl op seed, Fits z)
    {i : Nat} (hi : i ≤ xs.length) :
    Fits ((xs.take i).foldl op seed) := by
  apply safe
  apply List.mem_of_getElem? (i := i)
  rw [List.getElem?_scanl, ite_eq_left hi]

theorem foldFits (xs : List Int) (op : Int → Int → Int)
    (seed : Int) (safe : ∀ z ∈ xs.scanl op seed, Fits z) :
    Fits (xs.foldl op seed) := by
  simpa only [List.take_length] using foldPrefixFits xs op seed safe (Nat.le_refl _)

private theorem foldSelectFits (op : Int → Int → Int)
    (pick : ∀ a b, op a b = a ∨ op a b = b)
    (xs : List Int) (seed : Int) (initial : Fits seed) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl op seed) := by
  induction xs generalizing seed with
  | nil => exact initial
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih
    · rcases pick seed a with left | right
      · rwa [left]
      · rw [right]; exact items a (by simp)
    · intro x hx
      exact items x (List.mem_cons_of_mem _ hx)

theorem foldMaxFits (xs : List Int) (seed : Int) (initial : Fits seed) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl max seed) :=
  foldSelectFits max (by intro a b; rw [Int.max_def]; split <;> simp) xs seed initial items

theorem foldMinFits (xs : List Int) (seed : Int) (initial : Fits seed) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl min seed) :=
  foldSelectFits min (by intro a b; rw [Int.min_def]; split <;> simp) xs seed initial items

/-- Select a position by comparing each candidate to the current winner.
    On empty input zero denotes the end. On a singleton either choice
    in the first comparison selects position zero. -/
def argIndex (xs : List Int) (better : Int → Int → Bool) : Nat :=
  (xs.zipIdx.foldl (fun best entry => if better entry.1 best.1 then entry else best)
    (xs.headD 0, 0)).2

/-- The retained pair always comes from the view, so both the index
    and the value at that index refer to the same element. -/
private theorem argEntryMem (xs : List Int) (better : Int → Int → Bool)
    (h : 0 < xs.length) :
    xs.zipIdx.foldl (fun best entry => if better entry.1 best.1 then entry else best)
      (xs.headD 0, 0) ∈ xs.zipIdx := by
  apply List.foldlRecOn
  · cases xs with
    | nil => contradiction
    | cons => exact List.mem_cons_self
  · intro best hb entry he
    split <;> assumption

theorem argIndexLt (xs : List Int) (better : Int → Int → Bool) (h : 0 < xs.length) :
    argIndex xs better < xs.length :=
  List.snd_lt_of_mem_zipIdx (argEntryMem xs better h)

theorem argIndexBound (xs : List Int) (better : Int → Int → Bool) :
    argIndex xs better ≤ xs.length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons => exact Nat.le_of_lt (argIndexLt _ better (Nat.zero_lt_succ _))

theorem argIndexStart (xs : List Int) (better : Int → Int → Bool) :
    argIndex (xs.take 1) better = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [argIndex]

theorem argIndexInside (xs : List Int) (better : Int → Int → Bool) {i : Nat}
    (positive : 1 ≤ i) (inside : i < xs.length) :
    argIndex (xs.take i) better < i := by
  have size := List.length_take_of_le (Nat.le_of_lt inside)
  simpa only [size] using argIndexLt (xs.take i) better (by omega)

private theorem headOfPrefix (xs : List Int) {i : Nat} (positive : 1 ≤ i) :
    (xs.take (i+1)).headD 0 = (xs.take i).headD 0 := by
  cases i with
  | zero => contradiction
  | succ => cases xs <;> rfl

theorem argIndexStep (xs : List Int) (better : Int → Int → Bool) {i : Nat}
    (positive : 1 ≤ i) (inside : i < xs.length) :
    argIndex (xs.take (i+1)) better =
      if better xs[i] (getElem xs (argIndex (xs.take i) better)
        (Nat.lt_trans (argIndexInside xs better positive inside) inside))
      then i else argIndex (xs.take i) better := by
  have size := List.length_take_of_le (Nat.le_of_lt inside)
  have value := (List.mem_zipIdx' (argEntryMem (xs.take i) better (by omega))).2
  rw [List.getElem_take] at value
  unfold argIndex
  rw [headOfPrefix xs positive, List.take_succ_eq_append_getElem inside, List.zipIdx_append, List.zipIdx_singleton,
    size, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil, value]
  split <;> rfl

/-- The winning entry precedes every entry under a relation that ranks
    values and breaks ties by index. The comparison sees the new value
    first. Its index is strictly greater than the incumbent's. -/
theorem argIndex_spec (xs : List Int) (better : Int → Int → Bool)
    (R : Int → Nat → Int → Nat → Prop)
    (refl : ∀ x i, R x i x i)
    (trans : ∀ x i y j z k, R x i y j → R y j z k → R x i z k)
    (takeNew : ∀ x i y j, j < i → better x y = true → R x i y j)
    (keepOld : ∀ x i y j, j < i → ¬ better x y = true → R y j x i)
    (nonempty : 0 < xs.length) :
    ∃ hi : argIndex xs better < xs.length, ∀ j (hj : j < xs.length),
      R xs[argIndex xs better] (argIndex xs better) xs[j] j := by
  let top (n i : Nat) := ∃ hi : i < xs.length, ∀ j, j < n → ∀ hj : j < xs.length,
    R xs[i] i xs[j] j
  have prefixBest (n : Nat) (pos : 0 < n) (le : n ≤ xs.length) :
      top n (argIndex (xs.take n) better) := by
    induction n with
    | zero => omega
    | succ i ih =>
      by_cases first : i = 0
      · subst i
        rw [argIndexStart]
        refine ⟨nonempty, ?_⟩
        intro j lt _
        have : j = 0 := by omega
        subst j
        exact refl _ _
      have positive : 1 ≤ i := by omega
      have inside : i < xs.length := le
      obtain ⟨valid, best⟩ := ih positive (Nat.le_of_lt inside)
      have earlier := argIndexInside xs better positive inside
      rw [argIndexStep xs better positive inside]
      split
      · rename_i win
        refine ⟨inside, ?_⟩
        intro j lt hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | before
        · exact refl _ _
        · exact trans _ _ _ _ _ _ (takeNew _ _ _ _ earlier win) (best j before hj)
      · rename_i lose
        refine ⟨valid, ?_⟩
        intro j lt hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | before
        · exact keepOld _ _ _ _ earlier lose
        · exact best j before hj
  have all := prefixBest xs.length nonempty (Nat.le_refl _)
  rw [List.take_length] at all
  obtain ⟨hi, best⟩ := all
  exact ⟨hi, fun j hj => best j hj hj⟩

/-- A nonempty consumed prefix already fixes the seed for every later step. -/
theorem headFoldStep (xs : List Int) (op : Int → Int → Int) {i : Nat}
    (positive : 1 ≤ i) (inside : i < xs.length) :
    (xs.take (i+1)).foldl op ((xs.take (i+1)).headD 0) =
      op ((xs.take i).foldl op ((xs.take i).headD 0)) xs[i] := by
  rw [headOfPrefix xs positive, foldStep xs op _ inside]

theorem headMinStart (xs : List Int) (h : 0 < xs.length) :
    (xs.take 1).foldl min ((xs.take 1).headD 0) = xs[0] := by
  rw [List.take_succ_eq_append_getElem h]
  simp

theorem headMaxStart (xs : List Int) (h : 0 < xs.length) :
    (xs.take 1).foldl max ((xs.take 1).headD 0) = xs[0] := by
  rw [List.take_succ_eq_append_getElem h]
  simp

private theorem headSeedMem (xs : List Int) (h : 0 < xs.length) : xs.headD 0 ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons => exact List.mem_cons_self

theorem headMin_spec (xs : List Int) (h : 0 < xs.length) :
    xs.foldl min (xs.headD 0) ∈ xs ∧ ∀ x ∈ xs, xs.foldl min (xs.headD 0) ≤ x := by
  have mem := headSeedMem xs h
  rw [List.foldl_min_eq_min (List.ne_nil_of_mem mem), Int.min_eq_right (List.min_le_of_mem mem)]
  exact ⟨List.min_mem _, fun _ hx => List.min_le_of_mem hx⟩

theorem headMax_spec (xs : List Int) (h : 0 < xs.length) :
    xs.foldl max (xs.headD 0) ∈ xs ∧ ∀ x ∈ xs, x ≤ xs.foldl max (xs.headD 0) := by
  have mem := headSeedMem xs h
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem mem), Int.max_eq_right (List.le_max_of_mem mem)]
  exact ⟨List.max_mem _, fun _ hx => List.le_max_of_mem hx⟩

theorem headMinFits (xs : List Int) (h : 0 < xs.length) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl min (xs.headD 0)) :=
  items _ (headMin_spec xs h).1

theorem headMaxFits (xs : List Int) (h : 0 < xs.length) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl max (xs.headD 0)) :=
  items _ (headMax_spec xs h).1

/-- Both ways of resolving ties select the same minimum value. -/
theorem headMin_argIndex (xs : List Int) (h : 0 < xs.length) (last : Bool) :
    xs.foldl min (xs.headD 0) =
      getElem xs (argIndex xs (fun x y => if last then decide (x ≤ y) else decide (x < y)))
        (argIndexLt xs _ h) := by
  obtain ⟨mem, lower⟩ := headMin_spec xs h
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
  obtain ⟨_, best⟩ := argIndex_spec xs (fun x y => if last then decide (x ≤ y) else decide (x < y))
    (fun x _ y _ => x ≤ y) (by intros; omega) (by intros; omega)
    (by cases last <;> simp; intros; omega) (by cases last <;> simp; intros; omega) h
  exact Int.le_antisymm (lower _ (List.getElem_mem _)) (eq ▸ best i hi)

/-- Both ways of resolving ties select the same maximum value. -/
theorem headMax_argIndex (xs : List Int) (h : 0 < xs.length) (last : Bool) :
    xs.foldl max (xs.headD 0) =
      getElem xs (argIndex xs (fun x y => if last then decide (x ≥ y) else decide (x > y)))
        (argIndexLt xs _ h) := by
  obtain ⟨mem, upper⟩ := headMax_spec xs h
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
  obtain ⟨_, best⟩ := argIndex_spec xs (fun x y => if last then decide (x ≥ y) else decide (x > y))
    (fun x _ y _ => y ≤ x) (by intros; omega) (by intros; omega)
    (by cases last <;> simp; intros; omega) (by cases last <;> simp; intros; omega) h
  exact Int.le_antisymm (eq ▸ best i hi) (upper _ (List.getElem_mem _))

/-- Compare each reading with the accumulated record *before* that
    reading. The final record has no corresponding reading in this batch. -/
def recordCount (xs : List Int) (key : Int) (combine : Int → Int → Int)
    (hit : Int → Int → Bool) : Nat :=
  ((xs.scanl combine key).zip xs).countP (fun pair => hit pair.2 pair.1)

theorem recordBound (xs : List Int) (key : Int) (combine : Int → Int → Int)
    (hit : Int → Int → Bool) :
    recordCount xs key combine hit ≤ xs.length :=
  Nat.le_trans List.countP_le_length (by simp)

theorem recordPrefix (xs : List Int) (key : Int) (combine : Int → Int → Int)
    (hit : Int → Int → Bool) (i : Nat) :
    recordCount (xs.take i) key combine hit ≤ i :=
  Nat.le_trans (recordBound _ _ _ _) (List.length_take_le i xs)

/-- To count records across a batch boundary, pass the final record
    from the first batch to the next one. -/
theorem recordAppend (xs ys : List Int) (key : Int) (combine : Int → Int → Int)
    (hit : Int → Int → Bool) :
    recordCount (xs ++ ys) key combine hit =
      recordCount xs key combine hit + recordCount ys (xs.foldl combine key) combine hit := by
  unfold recordCount
  induction xs generalizing key with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append, List.scanl_cons, List.zip_cons_cons, List.countP_cons, List.foldl_cons]
    rw [ih, Nat.add_right_comm]

theorem recordStep (xs : List Int) (key : Int) (combine : Int → Int → Int)
    (hit : Int → Int → Bool) {i : Nat} (h : i < xs.length) :
    recordCount (xs.take (i+1)) key combine hit =
      if hit xs[i] ((xs.take i).foldl combine key)
      then recordCount (xs.take i) key combine hit + 1
      else recordCount (xs.take i) key combine hit := by
  rw [List.take_succ_eq_append_getElem h, recordAppend]
  simp only [recordCount, List.scanl_cons, List.zip_cons_cons, List.countP_cons]
  split <;> rfl

/-- A strict or inclusive comparison with the running extremum tests
    the caller's initial record and every earlier reading. -/
theorem recordStep_iff (xs : List Int) (key : Int) (combine : Int → Int → Int)
    (hit : Int → Int → Bool) (both : ∀ x a b, hit x (combine a b) = (hit x a && hit x b))
    {i : Nat} (h : i < xs.length) :
    recordCount (xs.take (i+1)) key combine hit = recordCount (xs.take i) key combine hit + 1 ↔
      ∀ z ∈ key :: xs.take i, hit xs[i] z = true := by
  have earlier (ys : List Int) (seed : Int) :
      hit xs[i] (ys.foldl combine seed) = true ↔ ∀ z ∈ seed :: ys, hit xs[i] z = true := by
    induction ys generalizing seed with
    | nil => simp
    | cons a ys ih =>
      rw [List.foldl_cons, ih]
      simp [both, and_assoc]
  rw [recordStep xs key combine hit h, ← earlier]
  split <;> simp [*]

/-- One more transaction adds exactly one balance to the scan. -/
theorem balanceStep (xs : List Int) (key : Int) (combine : Int → Int → Int)
    {i : Nat} (inside : i < xs.length) :
    ((xs.take (i+1)).scanl (· + ·) key).foldl combine key =
      combine (((xs.take i).scanl (· + ·) key).foldl combine key)
        (((xs.take i).foldl (· + ·) key) + xs[i]) := by
  rw [List.take_succ_eq_append_getElem inside, List.scanl_append, List.foldl_append]
  rfl

private theorem balanceHead (xs : List Int) (key : Int) :
    (xs.scanl (· + ·) key).headD 0 = key := by
  cases xs <;> simp [List.scanl_cons]

theorem balanceMinFits (xs : List Int) (key : Int)
    (safe : ∀ z ∈ xs.scanl (· + ·) key, Fits z) :
    Fits ((xs.scanl (· + ·) key).foldl min key) := by
  simpa only [balanceHead] using headMinFits _ (by simp) safe

theorem balanceMaxFits (xs : List Int) (key : Int)
    (safe : ∀ z ∈ xs.scanl (· + ·) key, Fits z) :
    Fits ((xs.scanl (· + ·) key).foldl max key) := by
  simpa only [balanceHead] using headMaxFits _ (by simp) safe

/-- The opening balance is the value at prefix zero, even on an empty batch. -/
private theorem balancePrefix (xs : List Int) (key best : Int) (R : Int → Int → Prop)
    (spec : best ∈ xs.scanl (· + ·) key ∧ ∀ x ∈ xs.scanl (· + ·) key, R best x) :
    (∃ i ≤ xs.length, best = (xs.take i).foldl (· + ·) key) ∧
      ∀ j ≤ xs.length, R best ((xs.take j).foldl (· + ·) key) := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem spec.1
  rw [List.getElem_scanl] at eq
  refine ⟨⟨i, by simpa [Nat.lt_succ_iff] using hi, eq.symm⟩, ?_⟩
  intro j hj
  apply spec.2
  apply List.mem_of_getElem? (i := j)
  rw [List.getElem?_scanl, ite_eq_left hj]

theorem balanceMin_spec (xs : List Int) (key : Int) :
    (∃ i ≤ xs.length, (xs.scanl (· + ·) key).foldl min key = (xs.take i).foldl (· + ·) key) ∧
    ∀ j ≤ xs.length, (xs.scanl (· + ·) key).foldl min key ≤ (xs.take j).foldl (· + ·) key := by
  apply balancePrefix xs key _ (· ≤ ·)
  simpa only [balanceHead] using headMin_spec (xs.scanl (· + ·) key) (by simp)

theorem balanceMax_spec (xs : List Int) (key : Int) :
    (∃ i ≤ xs.length, (xs.scanl (· + ·) key).foldl max key = (xs.take i).foldl (· + ·) key) ∧
    ∀ j ≤ xs.length, (xs.take j).foldl (· + ·) key ≤ (xs.scanl (· + ·) key).foldl max key := by
  apply balancePrefix xs key _ (· ≥ ·)
  simpa only [balanceHead] using headMax_spec (xs.scanl (· + ·) key) (by simp)

end Theseus.Framework.Buffer.Scalar
