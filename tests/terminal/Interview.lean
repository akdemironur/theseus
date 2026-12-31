import Theseus.Terminal.QueryExamples

/-! A question supplies a list and a key. Its answer includes the possibility
    that the list is outside the intended domain. -/
namespace Theseus.Terminal.Query.Interview

/-- A single admitted probe gives a distinct signed answer for every
    member of the same family the terminal offers. -/
theorem fold_question_separates :
    (folds.map (fun op => op.answer [-2] 3)).Nodup ∧
    (folds.map (fun op => op.answer [-2] 3)) = [some (-2), some 3, some 1, some (-6)] := by
  decide

/-- The interview enforces the generated domain for sums and products.
    The scan includes the seed, all intermediate values and the final result. -/
theorem arithmetic_answer_iff (kind : QueryBridge.Arithmetic) (xs : List Int) (key z : Int) :
    let combine : Int → Int → Int := match kind with
      | .sum | .balanceMin | .balanceMax => (· + ·)
      | .product => (· * ·)
    kind.answer? xs key = some z ↔
      (xs.length ≤ 2147483647 ∧ (∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧
       ∀ y ∈ xs.scanl combine key, -2147483648 ≤ y ∧ y ≤ 2147483647) ∧
      z = (match kind with
        | .balanceMin => (xs.scanl combine key).foldl min key
        | .balanceMax => (xs.scanl combine key).foldl max key
        | .sum | .product => xs.foldl combine key) := by
  intro combine
  let fits := fun x : Int => -2147483648 ≤ x && x ≤ 2147483647
  change (do
    guard (xs.length ≤ 2147483647 && xs.all fits)
    guard ((xs.scanl combine key).all fits)
    (match kind with
      | .balanceMin => some ((xs.scanl combine key).foldl min key)
      | .balanceMax => some ((xs.scanl combine key).foldl max key)
      | .sum | .product => (xs.scanl combine key).getLast?)) = some z ↔ _
  have check (b : Bool) (r : Option Int) : (do guard b; r) = some z ↔ b ∧ r = some z := by
    cases b <;> simp [guard, Option.bind]
  rw [check, check]
  cases kind <;> simp [fits, and_assoc, List.getLast?_scanl, eq_comm (a := z)]

theorem balance_question_separates :
    let answers := (folds ++ balances).map fun op => op.answer balanceProbe.1 balanceProbe.2
    balanceProbe.1.length = 2 ∧ answers.Nodup ∧
      answers = [some (-4), some 5, some (-1), some 40, some (-2), some 3] := by decide

/-- On a single transaction the final balance is either the low or the
    high. An excluded addition is excluded by all three contracts. -/
theorem balance_question_minimal (xs : List Int) (key : Int)
    (distinct : ((folds ++ balances).map fun op => op.answer xs key).Nodup) :
    2 ≤ xs.length := by
  let f := fun k => (Operation.arithmetic k).answer xs key
  have separate : [f .sum, f .balanceMin, f .balanceMax].Nodup := by
    apply List.Nodup.sublist _ distinct
    repeat' first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
  suffices collision : xs.length < 2 → f .sum = f .balanceMin ∨ f .sum = f .balanceMax by
    apply Nat.le_of_not_lt
    intro h
    rcases collision h with same | same <;> simp [same] at separate
  intro short
  unfold f
  match xs with
  | [] => left; simp [Operation.answer, QueryBridge.Arithmetic.answer?]
  | [x] =>
    by_cases h : key + x ≤ key
    · left
      simp [Operation.answer, QueryBridge.Arithmetic.answer?, List.scanl_cons, Int.min_eq_right h]
    · right
      simp [Operation.answer, QueryBridge.Arithmetic.answer?, List.scanl_cons, Int.max_eq_right (by omega : key ≤ key + x)]
  | _ :: _ :: _ => simp at short; omega

private def fits (x : Int) : Bool := -2147483648 ≤ x && x ≤ 2147483647

-- Generalize the initial accumulator to reason about the interview loop.
private def checkedSum (cs : List CountWhere.Clause) (xs : List Int) (key start : Int) :
    Option Int := do
  let mut acc := start
  for x in xs do
    if CountWhere.matches cs x key then
      acc := acc + x
      guard (fits acc)
  return acc

private theorem checkedSum_iff (cs : List CountWhere.Clause) (xs : List Int) (key start z : Int)
    (safe : fits start) :
    let combine := fun (acc x : Int) => if CountWhere.matches cs x key then acc + x else acc
    checkedSum cs xs key start = some z ↔
      (∀ y ∈ xs.scanl combine start, fits y) ∧ z = xs.foldl combine start := by
  intro combine
  induction xs generalizing start with
  | nil => simp [checkedSum, safe, eq_comm (a := start)]
  | cons x xs ih =>
    by_cases hit : CountWhere.matches cs x key
    · by_cases ok : fits (start + x)
      · simpa [checkedSum, combine, hit, safe, ok, List.forIn_cons, guard] using ih (start + x) ok
      · have bad : start + x ∈ xs.scanl combine (start + x) :=
          List.mem_of_getElem? (i := 0) List.getElem?_scanl_zero
        simp [checkedSum, combine, hit, safe, ok, List.forIn_cons, guard, failure]
        exact fun h => False.elim (ok (h _ bad))
    · simpa [checkedSum, combine, hit, safe, List.forIn_cons] using ih start safe

/-- Signed filtered sums check the key and every input, including misses.
    Every prefix must fit even when later terms cancel an overflow. -/
theorem sumWhere_answer_iff (cs : List CountWhere.Clause) (xs : List Int) (key z : Int) :
    let combine := fun (acc x : Int) => if CountWhere.matches cs x key then acc + x else acc
    (Operation.sumWhere cs).answer xs key = some z ↔
      (xs.length ≤ 2147483647 ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧
       ∀ y ∈ xs.scanl combine 0, -2147483648 ≤ y ∧ y ≤ 2147483647) ∧
      z = xs.foldl combine 0 := by
  intro combine
  change (do
    guard (xs.length ≤ 2147483647 && (key :: xs).all fits)
    checkedSum cs xs key 0) = some z ↔ _
  have check (b : Bool) (r : Option Int) : (do guard b; r) = some z ↔ b ∧ r = some z := by
    cases b <;> simp [guard, Option.bind]
  have h := checkedSum_iff cs xs key 0 z (by decide)
  dsimp only at h
  rw [check, h]
  simp [fits, and_assoc, combine]

/-- The interview returns the integer encoding of each quantified predicate. -/
theorem flag_answers (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    let hit := fun x => CountWhere.matches cs x key
    (Operation.filtered .anyHit cs).answer xs key = some ((xs.any hit).toNat : Int) ∧
    (Operation.filtered .allHit cs).answer xs key = some ((xs.all hit).toNat : Int) :=
  ⟨rfl, rfl⟩

private theorem bit_is_one (b : Bool) : (b.toNat : Int) = 1 ↔ b = true := by
  cases b <;> decide

theorem anyHit_iff (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    (Operation.filtered .anyHit cs).answer xs key = some 1 ↔
      ∃ x ∈ xs, CountWhere.matches cs x key := by
  rw [(flag_answers cs xs key).1]
  simp [bit_is_one]

theorem allHit_iff (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    (Operation.filtered .allHit cs).answer xs key = some 1 ↔
      ∀ x ∈ xs, CountWhere.matches cs x key := by
  rw [(flag_answers cs xs key).2]
  simp [bit_is_one]

/-- The empty list separates the two operations even for different filters. -/
theorem flag_empty (a b : List CountWhere.Clause) (key : Int) :
    (Operation.filtered .anyHit a).answer [] key = some 0 ∧
    (Operation.filtered .allHit b).answer [] key = some 1 :=
  ⟨rfl, rfl⟩

theorem flag_zero_or_one (mode : Scan) (member : mode ∈ flagScans)
    (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    (Operation.filtered mode cs).answer xs key = some 0 ∨
    (Operation.filtered mode cs).answer xs key = some 1 := by
  have bit (b : Bool) : (b.toNat : Int) = 0 ∨ (b.toNat : Int) = 1 := by cases b <;> simp
  simp [flagScans] at member
  rcases member with rfl | rfl
  · rw [(flag_answers cs xs key).1]
    exact (bit _).imp (congrArg some) (congrArg some)
  · rw [(flag_answers cs xs key).2]
    exact (bit _).imp (congrArg some) (congrArg some)

/-- The first failure determines both the length bound and the exact
    prefix lengths accepted by this predicate. -/
private theorem matchingPrefix (xs : List Int) (hit : Int → Bool) :
    let n := xs.findIdx fun x => !(hit x)
    n ≤ xs.length ∧ ∀ i, i ≤ n ↔ i ≤ xs.length ∧ ∀ x ∈ xs.take i, hit x := by
  intro n
  have bound : n ≤ xs.length := List.findIdx_le_length
  refine ⟨bound, fun i => ?_⟩
  have eq := List.findIdx_eq_length (xs := xs.take i) (p := fun x => !(hit x))
  simp at eq
  rw [← eq]
  unfold n at bound ⊢
  omega

/-- The interview returns the length of the maximal matching prefix.
    This includes zero for empty input or an immediate miss. -/
theorem leading_answer (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    let n := CountWhere.answer .leading cs xs key
    (Operation.filtered .leading cs).answer xs key = some (n : Int) ∧
      n ≤ xs.length ∧ ∀ i, i ≤ n ↔ i ≤ xs.length ∧ ∀ x ∈ xs.take i, CountWhere.matches cs x key :=
  ⟨rfl, matchingPrefix xs (fun x => CountWhere.matches cs x key)⟩

/-- A suffix of length i occupies the final i positions in the input.
    Its maximal length does not depend on earlier runs. -/
theorem trailing_answer (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    let n := CountWhere.answer .trailing cs xs key
    (Operation.filtered .trailing cs).answer xs key = some (n : Int) ∧
      n ≤ xs.length ∧ ∀ i, i ≤ n ↔ i ≤ xs.length ∧
        ∀ x ∈ xs.drop (xs.length - i), CountWhere.matches cs x key := by
  refine ⟨rfl, ?_⟩
  have h := matchingPrefix xs.reverse (fun x => CountWhere.matches cs x key)
  simp only [List.length_reverse, List.take_reverse, List.mem_reverse] at h
  exact h

/-- One example distinguishes the three run lengths from the total count. -/
theorem run_lengths_separate (cs : List CountWhere.Clause) (key x y : Int)
    (hit : CountWhere.matches cs x key) (miss : CountWhere.matches cs y key = false) :
    let xs := [y,x,x,y,x]
    runScans.map (fun mode => (Operation.filtered mode cs).answer xs key) =
      [some 0, some 1, some 2, some 3] := by
  unfold CountWhere.matches at hit miss
  simp [runScans, Operation.answer, CountWhere.answer, CountWhere.count, List.findIdx_cons, hit, miss,
    show List.range 6 = [0,1,2,3,4,5] by rfl, -List.all_eq_true, -List.all_eq_false]

/-- A missing match has a signed return value and remains in the domain. -/
theorem indexWhere_answer (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    (Operation.indexWhere cs).answer xs key =
      some (let i := xs.findIdx (fun x => CountWhere.matches cs x key)
            if i < xs.length then (i : Int) else -1) := rfl

theorem indexWhere_miss_iff (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    (Operation.indexWhere cs).answer xs key = some (-1) ↔
      ∀ x ∈ xs, CountWhere.matches cs x key = false := by
  let hit := fun x => CountWhere.matches cs x key
  have bound := List.findIdx_le_length (xs := xs) (p := hit)
  refine Iff.trans ?_ (List.findIdx_eq_length (xs := xs) (p := hit))
  simp only [indexWhere_answer, Option.some.injEq, hit] at bound ⊢
  split <;> omega

/-- Returning an index requires a hit there and a miss at every earlier position. -/
theorem indexWhere_hit_iff (cs : List CountWhere.Clause) (xs : List Int) (key : Int)
    (i : Nat) (inside : i < xs.length) :
    (Operation.indexWhere cs).answer xs key = some (i : Int) ↔
      CountWhere.matches cs xs[i] key = true ∧
        ∀ j (earlier : j < i), CountWhere.matches cs (xs[j]'(Nat.lt_trans earlier inside)) key = false := by
  refine Iff.trans ?_ (List.findIdx_eq (p := fun x => CountWhere.matches cs x key) inside)
  simp only [indexWhere_answer, Option.some.injEq]
  split <;> omega

theorem indexWhere_range (cs : List CountWhere.Clause) (xs : List Int) (key z : Int)
    (result : (Operation.indexWhere cs).answer xs key = some z) :
    z = -1 ∨ (0 ≤ z ∧ z < (xs.length : Int)) := by
  simp only [indexWhere_answer, Option.some.injEq] at result
  split at result <;> omega

/-- The last matching position is one less than the exclusive end offset.
    The final subtraction is signed so that a zero offset gives −1. -/
theorem lastIndexWhere_answer (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    (Operation.lastIndexWhere cs).answer xs key =
      some (((xs.length - xs.reverse.findIdx (fun x => CountWhere.matches cs x key) : Nat) : Int) - 1) :=
  rfl

theorem lastIndexWhere_miss_iff (cs : List CountWhere.Clause) (xs : List Int) (key : Int) :
    (Operation.lastIndexWhere cs).answer xs key = some (-1) ↔
      ∀ x ∈ xs, CountWhere.matches cs x key = false := by
  let hit := fun x => CountWhere.matches cs x key
  have bound := List.findIdx_le_length (xs := xs.reverse) (p := hit)
  have miss := List.findIdx_eq_length (xs := xs.reverse) (p := hit)
  simp only [List.length_reverse, List.mem_reverse, hit] at bound miss
  rw [lastIndexWhere_answer, Option.some.injEq, ← miss]
  omega

/-- A returned index matches and every later position fails the filter. -/
theorem lastIndexWhere_hit_iff (cs : List CountWhere.Clause) (xs : List Int) (key : Int)
    (i : Nat) (inside : i < xs.length) :
    (Operation.lastIndexWhere cs).answer xs key = some (i : Int) ↔
      CountWhere.matches cs xs[i] key = true ∧
        ∀ j (_ : i < j) (valid : j < xs.length), CountWhere.matches cs xs[j] key = false := by
  have rev (j : Nat) (valid : j < xs.length) :
      xs.reverse[xs.length - 1 - j]'(by rw [List.length_reverse]; omega) = xs[j] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have insideRev : xs.length - 1 - i < xs.reverse.length := by rw [List.length_reverse]; omega
  refine Iff.trans ?_ ((List.findIdx_eq (p := fun x => CountWhere.matches cs x key) insideRev).trans ?_)
  · rw [lastIndexWhere_answer, Option.some.injEq]
    omega
  · rw [rev i inside]
    apply and_congr_right
    intro _
    constructor
    · intro h j later valid
      rw [← rev j valid]
      exact h _ (by omega)
    · intro h j earlier
      rw [List.getElem_reverse]
      exact h _ (by omega) (by omega)

theorem lastIndexWhere_range (cs : List CountWhere.Clause) (xs : List Int) (key z : Int)
    (result : (Operation.lastIndexWhere cs).answer xs key = some z) :
    z = -1 ∨ (0 ≤ z ∧ z < (xs.length : Int)) := by
  rw [lastIndexWhere_answer, Option.some.injEq] at result
  omega

private theorem countBefore (xs : List Int) (key : Int) (sorted : xs.Pairwise (· ≤ ·)) :
    xs.countP (· < key) = xs.findIdx (key ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : x < key
    · simp [List.findIdx_cons, h, Int.not_le.mpr h, ih tail]
    · simp [List.findIdx_cons, h, Int.not_lt.mp h]
      exact fun y hy => Int.le_trans (Int.not_lt.mp h) (head y hy)

private theorem countThrough (xs : List Int) (key : Int) (sorted : xs.Pairwise (· ≤ ·)) :
    xs.countP (· ≤ key) = xs.findIdx (key < ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : x ≤ key
    · simp [List.findIdx_cons, h, Int.not_lt.mpr h, ih tail]
    · simp [List.findIdx_cons, h, Int.not_le.mp h]
      exact fun y hy => Int.lt_of_lt_of_le (Int.not_le.mp h) (head y hy)

private def asCount : Kind → Kind
  | .lower => .lt
  | .upper => .le
  | k => k

private theorem asCount_correct (k : Kind) (xs : List Int) (key : Int)
    (defined : predict xs key k ≠ none) :
    predict xs key k = predict xs key (asCount k) := by
  cases k <;> try rfl
  · by_cases sorted : xs.Pairwise (· ≤ ·)
    · simp [predict, asCount, Kind.sorted, guard, sorted, countBefore xs key sorted]
    · simp [predict, guard, sorted, show Kind.lower.sorted = true by rfl] at defined
  · by_cases sorted : xs.Pairwise (· ≤ ·)
    · simp [predict, asCount, Kind.sorted, guard, sorted, countThrough xs key sorted]
    · simp [predict, guard, sorted, show Kind.upper.sorted = true by rfl] at defined

/-- The three singleton comparisons distinguish every return rule on the
    shared domain. Searches can agree with counts on sorted inputs. -/
theorem singleton_probes_complete (a b : Kind)
    (h : predict [-1] 0 a = predict [-1] 0 b ∧ predict [0] 0 a = predict [0] 0 b ∧
      predict [1] 0 a = predict [1] 0 b)
    (xs : List Int) (key : Int) (ha : predict xs key a ≠ none) (hb : predict xs key b ≠ none) :
    predict xs key a = predict xs key b := by
  have same : asCount a = asCount b := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rw [asCount_correct a xs key ha, asCount_correct b xs key hb, same]

/-- One inversion detects every difference in the named queries' domains. -/
theorem domain_probe_complete (a b : Kind)
    (h : (predict [1, 0] 0 a).isSome = (predict [1, 0] 0 b).isSome)
    (xs : List Int) (key : Int) :
    (predict xs key a).isSome = (predict xs key b).isSome := by
  have same : a.sorted = b.sorted := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  unfold predict
  rw [same]
  cases b.sorted
  · rfl
  · by_cases sorted : xs.Pairwise (· ≤ ·) <;> simp [guard, sorted]
    rfl

/-- Connect the finite comparison above to the boundary probes used for
    two named queries. Neither contributes any literal thresholds. -/
theorem named_return_probes_complete (a b : Kind)
    (h : ∀ p ∈ CountWhere.probes [], predict [p.1] p.2 a = predict [p.1] p.2 b)
    (xs : List Int) (key : Int) (ha : predict xs key a ≠ none) (hb : predict xs key b ≠ none) :
    predict xs key a = predict xs key b := by
  exact singleton_probes_complete a b
    ⟨h (-1,0) (by decide), h (0,0) (by decide), h (1,0) (by decide)⟩ xs key ha hb

theorem one_insufficient (xs : List Int) (key : Int) :
    ¬ Function.Injective (predict xs key) := by
  intro inj
  by_cases sorted : xs.Pairwise (· ≤ ·)
  · have collision : predict xs key .lt = predict xs key .lower := by
      simp [predict, Kind.sorted, guard, sorted, countBefore xs key sorted]
    cases inj collision
  · have collision : predict xs key .lower = predict xs key .upper := by
      simp [predict, guard, sorted, show Kind.lower.sorted = true by rfl,
        show Kind.upper.sorted = true by rfl]
      rfl
    cases inj collision

/-- Every unsorted input excludes both searches. Every sorted input
    makes lower bound coincide with the strict threshold count. -/
theorem keyed_one_insufficient (xs : List Int) (key : Int) :
    ¬(keyedModes.map fun op => op.answer xs key).Nodup := by
  intro distinct
  have names : (kinds.map Operation.named).Sublist keyedModes := by
    unfold keyedModes keyedCore
    repeat' first | exact List.Sublist.refl _ | apply List.Sublist.trans _ (List.sublist_append_left _ _)
  have named := List.Nodup.sublist (names.map _) distinct
  let f := fun k => (Operation.named k).answer xs key
  have distinctThree : [f .lt, f .lower, f .upper].Nodup := by
    apply List.Nodup.sublist _ named
    repeat' first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
  by_cases sorted : xs.Pairwise (· ≤ ·)
  · have collision : f .lt = f .lower := by
      simp [f, Operation.answer, predict, Kind.sorted, guard, sorted, countBefore xs key sorted]
    simp [collision] at distinctThree
  · have collision : f .lower = f .upper := by
      simp [f, Operation.answer, predict, guard, sorted, show Kind.lower.sorted = true by rfl,
        show Kind.upper.sorted = true by rfl]
      rfl
    simp [collision] at distinctThree

/-- For the original set of 18 scalar queries, two triples suffice. KeyedOptimal.lean
    proves the matching lower bound for this subset. -/
theorem keyed_core_batch :
    keyedCore.length = 18 ∧
    (keyedCore.map fun op =>
      (op.answer [-1,-1,-2] (-3), op.answer [-1,0,1] 1)).Nodup := by decide +kernel

/-- The admissible differences are the endpoint scores for each
    prefix, including zero whenever a new low or high is reached. -/
theorem excursion_answer_iff (kind : QueryBridge.Excursion) (xs : List Int) (key z : Int) :
    let gaps := match kind with
      | .rise => List.zipWith (fun x low => x - low) xs (xs.scanl min key).tail
      | .drop => List.zipWith (fun x high => high - x) xs (xs.scanl max key).tail
    (Operation.excursion kind).answer xs key = some z ↔
      (xs.length ≤ 2147483647 ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧
        ∀ d ∈ gaps, -2147483648 ≤ d ∧ d ≤ 2147483647) ∧ z = gaps.foldl max 0 := by
  intro gaps
  have check (b : Bool) (r : Option Int) :
      (do guard b; r) = some z ↔ b ∧ r = some z := by
    cases b <;> simp [guard, Option.bind]
  let fits := fun x : Int => -2147483648 ≤ x && x ≤ 2147483647
  change (do
    guard (xs.length ≤ 2147483647 && (key :: xs).all fits)
    guard (gaps.all fits)
    some (gaps.foldl max 0)) = some z ↔ _
  rw [check, check]
  simp [fits, and_assoc, eq_comm (b := z)]

theorem excursion_question_separates :
    let answers := (balances ++ excursions).map fun op => op.answer excursionProbe.1 excursionProbe.2
    answers.Nodup ∧ answers = [some (-1), some 1, some 3, some 0] := by decide

/-- Both extrema occur twice and neither sum is a valid start. -/
theorem window_question_separates :
    let answers := windows.map fun op => op.answer windowProbe.1 windowProbe.2
    answers.Nodup ∧ answers = [some (-1), some 4, some 0, some 1, some 2, some 3] := by
  decide +kernel

/-- A missing full window has a signed sentinel for positions.
    A short call is excluded if its partial sum overflows. -/
theorem window_short :
    windows.map (·.answer [1] 2) = [some 0, some 0, some (-1), some (-1), some (-1), some (-1)] ∧
    windows.map (·.answer [2147483647,1] 3) = List.replicate 6 none := by
  decide +kernel

/-- The two width-one probes approach zero from opposite sides. -/
theorem window_first_batch :
    let answers := windowFirsts.map fun op => windowFirstInputs.map fun p => op.answer p.1 p.2
    windowFirstInputs = [([-1,0],1), ([1,0],1)] ∧ answers.Nodup ∧
      answers = [[some 1, some 0], [some (-1), some 0],
        [some 0, some 1], [some 0, some (-1)], [some 1, some 1], [some 0, some 0]] := by
  decide +kernel

/-- Report the start of a full window. Only an early return can skip
    an overflowing addition or eviction. All input cells must fit. -/
theorem window_first_domain :
    windowFirsts.map (·.answer [4,-4,1,3] 2) = [some 0, some 2, some 0, some 1, some 0, some 1] ∧
    windowFirsts.map (·.answer [1] 2) = List.replicate 6 (some (-1)) ∧
    windowFirsts.map (·.answer [1] 0) = List.replicate 6 none ∧
    windowFirsts.map (·.answer [0,2147483648] 1) = List.replicate 6 none ∧
    windowFirsts.map (·.answer [2147483647,1] 3) = List.replicate 6 none ∧
    windowFirsts.map (·.answer [-1,1,2147483647] 2) = [some 0, none, some 0, none, some 0, none] ∧
    windowFirsts.map (·.answer [-1,2147483647,1,-1] 3) = [some 0, some 0, none, none, none, some 0] := by
  decide +kernel

/-- Even excluded calls must agree with the mathematical domain.
    The initial reference is checked on empty inputs as well. -/
theorem distance_answer_iff (mode : QueryBridge.Distance) (xs : List Int) (key z : Int) :
    let gaps := match mode with
      | .deviation => xs.map (· - key)
      | .variation => List.zipWith (· - ·) xs (key :: xs)
    let total := (gaps.map fun d => max d (-d)).sum
    (Operation.distance mode).answer xs key = some z ↔
      (xs.length ≤ 2147483647 ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧
        total ≤ 2147483647) ∧ z = total := by
  intro gaps total
  have check (b : Bool) (r : Option Int) :
      (do guard b; r) = some z ↔ b ∧ r = some z := by
    cases b <;> simp [guard, Option.bind]
  let fits := fun x : Int => -2147483648 ≤ x && x ≤ 2147483647
  change (do
    guard (xs.length ≤ 2147483647 && (key :: xs).all fits)
    guard (total ≤ 2147483647)
    some total) = some z ↔ _
  rw [check]
  by_cases h : total ≤ 2147483647 <;>
    simp [guard, h, fits, and_assoc, eq_comm (b := z)] <;> intros <;> exact nofun

theorem distance_question_minimal (xs : List Int) (key : Int)
    (distinct : (distances.map (·.answer xs key)).Nodup) : 2 ≤ xs.length := by
  simp [distances] at distinct
  match xs with
  | [] | [_] => exact (distinct rfl).elim
  | _ :: _ :: _ => simp

/-- The first deviation is shared. The second reading compares with
    either the fixed target or the previous reading. Both answers are
    unique even among the full set of keyed contracts. -/
theorem distance_question_separates :
    let answer := fun op : Operation => op.answer distanceProbe.1 distanceProbe.2
    let allAnswers := keyedModes.map answer
    distances.map answer = [some 4, some 5] ∧
      allAnswers.count (some 4) = 1 ∧ allAnswers.count (some 5) = 1 := by
  decide +kernel

/-- All individual distances fit. Which total overflows depends on
    whether the reference changes after the first reading. -/
theorem distance_accumulation :
    distances.map (·.answer [-2147483647,0] 0) = [some 2147483647, none] ∧
    distances.map (·.answer [-2147483647,-2147483647] 0) = [none, some 2147483647] := by
  decide +kernel

/-- The entire input must fit the ABI, but only sums through the first
    crossing must fit. On a miss, this checks every addition. -/
theorem crossing_answer_iff (mode : QueryBridge.Crossing) (xs : List Int) (key z : Int) :
    let sums := (xs.scanl (· + ·) 0).tail
    let i := sums.findIdx (mode.hit key)
    (Operation.crossing mode).answer xs key = some z ↔
      (xs.length ≤ 2147483647 ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧
        ∀ s ∈ sums.take (i+1), -2147483648 ≤ s ∧ s ≤ 2147483647) ∧
      z = (if i < sums.length then (i : Int) else -1) := by
  intro sums i
  have check (b : Bool) (r : Option Int) :
      (do guard b; r) = some z ↔ b ∧ r = some z := by
    cases b <;> simp [guard, Option.bind]
  change (do
    guard (xs.length ≤ 2147483647 && (key :: xs).all fits)
    guard ((sums.take (i+1)).all fits)
    some (if i < sums.length then (i : Int) else -1)) = some z ↔ _
  rw [check, check]
  simp [fits, and_assoc, eq_comm (b := z)]

/-- Regardless of the suffix, three comparisons stop together on the
    first element. Out-of-range inputs exclude every policy together. -/
private theorem crossing_triple (xs : List Int) (key : Int) :
    let f := fun mode => (Operation.crossing mode).answer xs key
    (f .ge = f .gt ∧ f .ge = f .ne) ∨ (f .ge = f .le ∧ f .ge = f .eq) ∨
    (f .le = f .lt ∧ f .le = f .ne) := by
  intro f
  unfold f
  match xs with
  | [] => left; simp [Operation.answer, QueryBridge.Crossing.answer?]
  | x :: tail =>
    have stop (a b : QueryBridge.Crossing) (ha : a.hit key x) (hb : b.hit key x) :
        (Operation.crossing a).answer (x :: tail) key =
        (Operation.crossing b).answer (x :: tail) key := by
      cases tail <;> simp [Operation.answer, QueryBridge.Crossing.answer?,
        List.scanl_cons, List.findIdx_cons, ha, hb]
    rcases Int.lt_trichotomy x key with h | h | h
    · right; right; constructor <;> apply stop <;> simp [QueryBridge.Crossing.hit] <;> omega
    · right; left; constructor <;> apply stop <;> simp [QueryBridge.Crossing.hit] <;> omega
    · left; constructor <;> apply stop <;> simp [QueryBridge.Crossing.hit] <;> omega

theorem crossing_one_insufficient (xs : List Int) (key : Int) :
    ¬(crossings.map (·.answer xs key)).Nodup := by
  rcases crossing_triple xs key with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> simp [crossings,h]

/-- A singleton can distinguish at most two policies within any triple.
    Even an invalid element cannot add a third answer. -/
private theorem short_collision (xs : List Int) (key : Int) (short : xs.length < 2)
    (a b c : QueryBridge.Crossing) :
    let f := fun mode => (Operation.crossing mode).answer xs key
    f a = f b ∨ f a = f c ∨ f b = f c := by
  intro f
  unfold f
  match xs with
  | [] => left; simp [Operation.answer, QueryBridge.Crossing.answer?]
  | [x] =>
    have same (u v : QueryBridge.Crossing) (h : u.hit key x = v.hit key x) :
        (Operation.crossing u).answer [x] key = (Operation.crossing v).answer [x] key := by
      simp [Operation.answer, QueryBridge.Crossing.answer?, List.scanl_cons, List.findIdx_cons, h]
    have pairs (i j k : Bool) : i = j ∨ i = k ∨ j = k := by decide +revert
    rcases pairs (a.hit key x) (b.hit key x) (c.hit key x) with h | h | h
    · exact .inl (same a b h)
    · exact .inr (.inl (same a c h))
    · exact .inr (.inr (same b c h))
  | _ :: _ :: _ => simp at short; omega

private theorem crossing_short_insufficient {α : Type} (combine : Option Int → Option Int → α)
    (xs ys : List Int) (a b : Int) (short : xs.length < 2) :
    ¬(crossings.map fun op => combine (op.answer xs a) (op.answer ys b)).Nodup := by
  rcases crossing_triple ys b with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩
  · rcases short_collision xs a short .ge .gt .ne with e | e | e <;> simp [crossings,← h,← g,e]
  · rcases short_collision xs a short .ge .le .eq with e | e | e <;> simp [crossings,← h,← g,e]
  · rcases short_collision xs a short .le .lt .ne with e | e | e <;> simp [crossings,← h,← g,e]

/-- Every fixed two-probe batch needs at least two cells on each side,
    even if the other side is arbitrarily long and uses a different key. -/
theorem crossing_batch_minimal (xs ys : List Int) (a b : Int)
    (distinct : (crossings.map fun op => (op.answer xs a, op.answer ys b)).Nodup) :
    2 ≤ xs.length ∧ 2 ≤ ys.length := by
  constructor
  · exact Nat.le_of_not_gt fun h => crossing_short_insufficient Prod.mk xs ys a b h distinct
  · exact Nat.le_of_not_gt fun h => crossing_short_insufficient (fun l r => (r,l)) ys xs b a h distinct

theorem crossing_batch :
    let answers := crossings.map fun op => crossingInputs.map fun p => op.answer p.1 p.2
    crossingInputs.map (·.1.length) = [2,2] ∧ answers.Nodup ∧
      answers = [[some 1, some 0], [some (-1), some 0],
        [some 0, some 1], [some 0, some (-1)], [some 1, some 1], [some 0, some 0]] := by
  decide +kernel

theorem crossing_stops_before_overflow :
    let tied : List (Option Int) := [some 0, none, some 0, none, some 0, none]
    crossings.map (·.answer [2147483647,1] 2147483647) = tied ∧
    crossings.map (·.answer [-2147483648,-1] (-2147483648)) = tied ∧
    crossings.map (·.answer [2147483647,1] 0) = [some 0, some 0, none, none, none, some 0] ∧
    crossings.map (·.answer [-2147483648,-1] 0) = [none, none, some 0, some 0, none, some 0] := by
  decide +kernel

/-- The first two probes still distinguish the original forty contracts.
    The third separates new first hits from each other and from the
    earliest optimal starts and the minimum sum. -/
theorem keyed_batch :
    let answers := fun op : Operation =>
      (op.answer keyedFirst.1 keyedFirst.2, op.answer keyedSecond.1 keyedSecond.2)
    let third := fun op : Operation => op.answer keyedThird.1 keyedThird.2
    keyedModes.length = 46 ∧ keyedFirst.1.length = 5 ∧ keyedSecond.1.length = 4 ∧
    keyedThird = ([0,1,-1,-2,2],1) ∧ ((keyedModes.take 40).map answers).Nodup ∧
    (keyedModes.map fun op => (answers op, third op)).Nodup ∧
    windowFirsts.map answers =
      [(some 1,none), (some 1,none), (some 0,none), (some 0,none), (some (-1),none), (some 0,none)] ∧
    windowFirsts.map third = [some 0, some 1, some 0, some 2, some 0, some 1] ∧
      crossings.map answers =
        [(some 4, some 0), (some 4, some 3), (some 0, some 0), (some 0, some (-1)),
         (some (-1), some 0), (some 0, some 3)] := by
  decide +kernel

/-- On the previous batch, exact equality mimics the inclusive upper
    crossing, and departure from equality mimics a strict drop. -/
theorem previous_crossing_batch :
    let answers := fun op : Operation =>
      (op.answer [-6,5,-1,0,4] 2, op.answer [-2,-2,-1,-1] (-2))
    ((keyedModes.take 38).map answers).Nodup ∧
      crossings.map answers =
        [(some 4, some 0), (some (-1), some (-1)), (some 0, some 0), (some 0, some 1),
         (some 4, some 0), (some 0, some 1)] := by
  decide +kernel

-- Neither earlier batch distinguishes strict from inclusive crossings.
private def legacyCrossings : List (Option Int × Option Int) :=
  [(some (-1), some 0), (some 0, some (-1))]

/-- The previous batch still identifies each of the 26 original
    targets. Only window contracts exclude both negative widths. -/
theorem previous_keyed_batch :
    let previous := keyedCore ++ recordModes ++ balances ++ excursions
    let answers := fun op : Operation =>
      (op.answer [-2,-2,-1,-1,-1] (-1), op.answer [1,-1,0,3] (-1))
    previous.length = 26 ∧
      (legacyCrossings ++ ((none, none) :: (previous ++ distances).map answers)).Nodup ∧
      crossings.map answers = legacyCrossings.flatMap (fun p => [p,p]) ++
        [(some (-1), some (-1)), (some 0, some 0)] ∧
      (windows ++ windowFirsts).map answers = List.replicate 12 (none, none) := by
  decide +kernel

/-- The batch offered for 28 contracts still separates those 28.
    The positive sums split first hits into two groups of three. -/
theorem previous_window_batch :
    let previous := keyedCore ++ recordModes ++ balances ++ excursions ++ windows.take 2
    let answers := fun op : Operation =>
      (op.answer [-2,-2,-1,-1,-1] (-1), op.answer [4,2,3,6] 2)
    previous.length = 28 ∧
      (legacyCrossings ++
        ((none, some 1) :: (none, some 2) :: (previous ++ distances).map answers)).Nodup ∧
      crossings.map answers = legacyCrossings.flatMap (fun p => [p,p]) ++
        [(some (-1), some (-1)), (some 0, some 0)] ∧
      (windows.drop 2).map answers =
        [(none, some 1), (none, some 1), (none, some 2), (none, some 2)] ∧
      windowFirsts.map answers =
        [(none,some 0), (none,some 0), (none,some (-1)), (none,some (-1)),
         (none,some (-1)), (none,some 0)] := by
  decide +kernel

private def keyedStep (target : Operation) (options : List Operation) :=
  let (xs, key) := keyedQuestion options
  options.filter fun (op : Operation) => op.answer xs key == target.answer xs key

/-- Replay the adaptive selector itself in addition to the fixed batch.
    Every answer leaves at most eight, then three, then one candidate. -/
theorem keyed_interview (target : Operation) (h : target ∈ keyedModes) :
    let first := keyedStep target keyedModes
    let second := keyedStep target first
    first.length ≤ 8 ∧ second.length ≤ 3 ∧ (keyedStep target second).length = 1 := by
  have all : keyedModes.all fun op =>
      let first := keyedStep op keyedModes
      let second := keyedStep op first
      first.length ≤ 8 && second.length ≤ 3 && (keyedStep op second).length == 1 := by rfl
  simpa [and_assoc] using List.all_eq_true.mp all target h

theorem two_suffice :
    Function.Injective (fun k => (predict [0, -1, -1] 0 k, predict [0, 1] 0 k)) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

-- A selection must survive review and replay. Use actual predictions,
-- including excluded inputs, and a non-default C++ argument order.
private def roundTripNamed (op : Operation) : Bool := Id.run do
  let args := if op.requiresKey then [".num key", ".ptr a", ".num xs.length"]
    else [".num xs.length", ".ptr a"]
  let key : Int := if op.requiresKey then -1 else 0
  let width : Int := if op.requiresKey then 2 else 0
  let rows : List Sample := [⟨[], key, op.answer [] key⟩,
    ⟨[1], width, op.answer [1] width⟩,
    ⟨[3,-1,4], width, op.answer [3,-1,4] width⟩]
  let source := renderSpec ⟨op, rows⟩ 6 (String.intercalate ", " args)
  let some q := reviewed? source | return false
  return q.op.name == op.name && q.keyed == op.requiresKey && q.arguments == args &&
    q.slots == 6 && !q.proof.isEmpty && q.samples.length == rows.length &&
    (q.samples.zip rows).all fun (a,b) => a.xs == b.xs && a.key == b.key && a.expected == b.expected

#guard keyedModes.all (·.requiresKey) && sliceModes.all (!·.requiresKey)
#guard ((keyedModes ++ sliceModes).map Operation.name).eraseDups.length == 92
#guard (keyedModes ++ sliceModes).all roundTripNamed

-- The claim suffix alone cannot pin a query across a change of App.program.
-- Round-trip the actual generator, including every argument order.
#guard kinds.all fun kind =>
  let a := ".ptr a"
  let n := ".num xs.length"
  let k := ".num key"
  [[a,n,k], [a,k,n], [n,a,k], [n,k,a], [k,a,n], [k,n,a]].all fun order =>
    let spec := renderSpec ⟨.named kind, []⟩ 5 (String.intercalate ", " order)
    generatedSpec spec && (generatedProof? spec).isSome

private def sampled : String :=
  let rows : List Sample := [⟨[], 0, some 0⟩, ⟨[-3,-3,1], -3, some 0⟩, ⟨[1,0], 0, none⟩]
  renderSpec ⟨.named .lower, rows⟩ 6 ".num key, .ptr a, .num xs.length"

#guard generatedSpec sampled
#guard !generatedSpec (sampled.replace "xs.findIdx" "program.funcs.length + xs.findIdx")
#guard !generatedSpec (sampled.replace "xs.length ≤" "0 < program.funcs.length ∧ xs.length ≤")
#guard !generatedSpec (sampled.replace ".num key," ".num xs.length,")
#guard !generatedSpec (sampled.replace "privateSlots : Nat := 6" "privateSlots : Nat := 3")
#guard !generatedSpec (sampled.replace "Audit.sample1" "Audit.sample4")
#guard !generatedSpec (sampled ++ "\n")

-- Rebuild the proof with the reviewed layout and cost. A domain exclusion
-- is an example about the spec and must not become a return guarantee.
#guard (generatedProof? sampled).any fun proof =>
  proof.contains "fun a n x => [.int x, .ptr a, .int n]" &&
  proof.contains "layout allowed (fun _ => 6)" &&
  proof.contains "Audit.call0 : ReturnsOn [] (0) 0" &&
  proof.contains "Audit.call1 : ReturnsOn [-3,-3,1] (-3) 0" &&
  !proof.contains "Audit.call2"
#guard (generatedProof? (sampled.replace "xs.findIdx" "program.funcs.length + xs.findIdx")).isNone

#guard (reviewed? sampled).any fun q =>
  (q.regression [] (-2147483648) 0).contains "query(-2147483648, xs, 0) == 0" &&
  (q.regression [-1, 5, 5] 5 1).contains "query(5, xs, 3) == 1"

-- A custom count must round trip through the typed input, including the
-- numeric endpoints. Metadata alone cannot authorize a changed objective.
private def readings : List CountWhere.Clause := [⟨.ge, .literal 0⟩, ⟨.le, .key⟩]
private def filtered : String :=
  renderSpec ⟨.countWhere readings, [⟨[-1,0,5,5,6], 5, some 3⟩]⟩ 5 ".ptr a, .num xs.length, .num key"

-- The generic empty-call witness must track the quantified operation.
#guard [(Scan.anyHit, 0), (Scan.allHit, 1)].all fun (mode, expected) =>
  let spec := renderSpec ⟨.filtered mode readings, []⟩ 5 ".ptr a, .num xs.length, .num key"
  (generatedProof? spec).any fun proof => proof.contains s!"Audit.empty : ReturnsOn [] 0 {expected} :="

#guard generatedSpec filtered
#guard !generatedSpec (filtered.replace "x ≤ key" "x < key")
#guard !generatedSpec (filtered.replace "\"<=\"" "\"<\"")
#guard CountWhere.count readings [-1,0,5,5,6] 5 == 3
#guard CountWhere.count readings [-1,0,5,5,6] (-1) == 0
#guard [CountWhere.Op.eq, .ne, .lt, .le, .gt, .ge].all fun op =>
  [CountWhere.Operand.key, .literal (-2147483648), .literal 2147483647].all fun rhs =>
    let clauses : List CountWhere.Clause := [⟨op, rhs⟩]
    (CountWhere.parse (CountWhere.encode clauses)).toOption == some clauses

end Theseus.Terminal.Query.Interview
