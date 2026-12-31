import Theseus.Terminal.QueryExamples

/-! Coverage of the singleton and repeated probes used by diff-query.
These statements compare scans, signed index searches, sums and named
counts on signed 32-bit inputs. They assume no C++ behavior. -/
namespace Theseus.Terminal.Query.CountWhere.Coverage

def Signed (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647

private def SameOrder (x n y m : Int) : Prop :=
  (x < n ↔ y < m) ∧ (n < x ↔ m < y)

-- These expressions are checked by definitional equality against probes
-- and count below. No assumption about the implementation is introduced.
private def anchors (cs : List Clause) : List Int :=
  let near := cs.flatMap fun c => match c.rhs with
    | .key => []
    | .literal n => [n, n-1, n+1]
  [0, -1, 1] ++ near ++ [-2147483648, 2147483647]

private theorem probe_mem {cs : List Clause} {y k : Int}
    (hy : y ∈ anchors cs) (sy : Signed y) (sk : Signed k)
    (near : k = y ∨ k = y - 1 ∨ k = y + 1) : (y,k) ∈ probes cs := by
  unfold probes
  refine List.mem_flatMap.mpr ⟨y, List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hy, ?_⟩), ?_⟩
  · change (decide (-2147483648 ≤ y) && decide (y ≤ 2147483647)) = true
    simpa [Signed] using sy
  · refine List.mem_map.mpr ⟨k, List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨?_, ?_⟩), rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr near
    · change (decide (-2147483648 ≤ k) && decide (k ≤ 2147483647)) = true
      simpa [Signed] using sk

private theorem nearby {cs : List Clause} {c : Clause} {n t : Int}
    (hc : c ∈ cs) (rhs : c.rhs = .literal n)
    (ht : t = n ∨ t = n-1 ∨ t = n+1) : t ∈ anchors cs := by
  unfold anchors
  refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c,hc,?_⟩))))
  simpa [rhs] using ht

-- Choose an anchor on the side of x that leaves room for a neighboring
-- key. Rounding down preserves strictness at n because n+1 is an anchor.
-- Rounding up uses n-1 symmetrically. The anchors -1 and 1 keep
-- nonzero inputs nonzero, even if the filters contain no literals.
private theorem representative (cs : List Clause) (x k : Int) (sx : Signed x) (sk : Signed k) :
    ∃ y j, (y,j) ∈ probes cs ∧ SameOrder x k y j ∧ (x ≠ 0 → y ≠ 0) ∧
      ∀ c ∈ cs, ∀ n, c.rhs = .literal n → SameOrder x n y n := by
  unfold Signed at sx sk
  by_cases side : k < x
  · let xs := (anchors cs).filter (fun t => decide (x ≤ t))
    have hi : (2147483647 : Int) ∈ xs := List.mem_filter.mpr ⟨by simp [anchors], by simpa using sx.2⟩
    let y := xs.min (List.ne_nil_of_mem hi)
    have hy : y ∈ xs := List.min_mem _
    obtain ⟨mem, upper⟩ := List.mem_filter.mp hy
    have xy : x ≤ y := of_decide_eq_true upper
    have bound : y ≤ 2147483647 := List.min_le_of_mem hi
    refine ⟨y, y-1, probe_mem mem ?_ ?_ (Or.inr (Or.inl rfl)), ?_, ?_, ?_⟩
    · unfold Signed; omega
    · unfold Signed; omega
    · unfold SameOrder; omega
    · intro nz zero
      have neg : (-1 : Int) ∈ xs := List.mem_filter.mpr ⟨by simp [anchors], decide_eq_true (by omega)⟩
      have : y ≤ -1 := List.min_le_of_mem neg
      omega
    intro c hc n rhs
    have least (t : Int) (atAnchor : t = n ∨ t = n-1 ∨ t = n+1) (ge : x ≤ t) : y ≤ t :=
      List.min_le_of_mem (l := xs) (List.mem_filter.mpr ⟨nearby hc rhs atAnchor, decide_eq_true ge⟩)
    have a := least n (by omega)
    have b := least (n-1) (by omega)
    unfold SameOrder
    omega
  · let xs := (anchors cs).filter (fun t => decide (t ≤ x))
    have lo : (-2147483648 : Int) ∈ xs := List.mem_filter.mpr ⟨by simp [anchors], by simpa using sx.1⟩
    let y := xs.max (List.ne_nil_of_mem lo)
    have hy : y ∈ xs := List.max_mem _
    obtain ⟨mem, lower⟩ := List.mem_filter.mp hy
    have yx : y ≤ x := of_decide_eq_true lower
    have bound : -2147483648 ≤ y := List.le_max_of_mem lo
    let j := if k = x then y else y+1
    refine ⟨y, j, probe_mem mem ?_ ?_ ?_, ?_, ?_, ?_⟩
    · unfold Signed; omega
    · unfold Signed j; split <;> omega
    · unfold j; split <;> omega
    · unfold SameOrder j; split <;> omega
    · intro nz zero
      have pos : (1 : Int) ∈ xs := List.mem_filter.mpr ⟨by simp [anchors], decide_eq_true (by omega)⟩
      have : 1 ≤ y := List.le_max_of_mem pos
      omega
    intro c hc n rhs
    have greatest (t : Int) (atAnchor : t = n ∨ t = n-1 ∨ t = n+1) (le : t ≤ x) : t ≤ y :=
      List.le_max_of_mem (l := xs) (List.mem_filter.mpr ⟨nearby hc rhs atAnchor, decide_eq_true le⟩)
    have a := greatest n (by omega)
    have b := greatest (n+1) (by omega)
    unfold SameOrder
    omega

private def eval (c : Clause) (x key : Int) : Bool :=
  let y := match c.rhs with | .key => key | .literal n => n
  match c.op with
  | .eq => x == y
  | .ne => x != y
  | .lt => x < y
  | .le => x ≤ y
  | .gt => x > y
  | .ge => x ≥ y

private theorem count_eq (cs : List Clause) (xs : List Int) (k : Int) :
    count cs xs k = xs.countP (fun x => cs.all (fun c => eval c x k)) := rfl

private theorem eval_agrees (c : Clause) {x k y j : Int}
    (key : SameOrder x k y j) (lit : ∀ n, c.rhs = .literal n → SameOrder x n y n) :
    eval c x k = eval c y j := by
  rcases c with ⟨op, rhs⟩
  cases rhs with
  | key =>
    unfold SameOrder at key
    cases op <;> apply Bool.eq_iff_iff.mpr <;> simp [eval] <;> omega
  | literal n =>
    have h := lit n rfl
    unfold SameOrder at h
    cases op <;> apply Bool.eq_iff_iff.mpr <;> simp [eval] <;> omega

private theorem same_count (cs : List Clause) {x k y j : Int}
    (h : ∀ c ∈ cs, eval c x k = eval c y j) : count cs [x] k = count cs [y] j := by
  have same : (cs.all fun c => eval c x k) = (cs.all fun c => eval c y j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun hx c hc => (h c hc) ▸ hx c hc, fun hy c hc => (h c hc).symm ▸ hy c hc⟩
  simp only [count_eq, List.countP_singleton, same]

private theorem count_representative (a b : List Clause) (x k : Int) (sx : Signed x) (sk : Signed k) :
    ∃ y j, (y,j) ∈ probes (a ++ b) ∧ (x ≠ 0 → y ≠ 0) ∧
      count a [x] k = count a [y] j ∧ count b [x] k = count b [y] j := by
  obtain ⟨y,j,mem,key,nz,lit⟩ := representative (a ++ b) x k sx sk
  exact ⟨y,j,mem,nz,
    same_count a fun c hc => eval_agrees c key (lit c (List.mem_append_left b hc)),
    same_count b fun c hc => eval_agrees c key (lit c (List.mem_append_right a hc))⟩

/-- Pairwise agreement on the generated probes implies equal counts on
    every signed input, even for arbitrary list lengths and duplicates. -/
theorem probes_complete (a b : List Clause)
    (agree : ∀ p ∈ probes (a ++ b), count a [p.1] p.2 = count b [p.1] p.2)
    (xs : List Int) (k : Int) (sx : ∀ x ∈ xs, Signed x) (sk : Signed k) :
    count a xs k = count b xs k := by
  rw [count_eq, count_eq]
  apply List.countP_congr
  intro x hx
  obtain ⟨y,j,mem,_,ha,hb⟩ := count_representative a b x k (sx x hx) sk
  have same := ha.trans ((agree (y,j) mem).trans hb.symm)
  simp only [count_eq, List.countP_singleton] at same
  grind only

private theorem probe_signed {cs : List Clause} {p : Int × Int} (hp : p ∈ probes cs) :
    Signed p.1 ∧ Signed p.2 := by
  unfold probes at hp
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  have a := (List.mem_filter.mp (List.mem_eraseDups.mp hx)).2
  have b := (List.mem_filter.mp (List.mem_eraseDups.mp hk)).2
  change (decide (-2147483648 ≤ x) && decide (x ≤ 2147483647)) = true at a
  change (decide (-2147483648 ≤ k) && decide (k ≤ 2147483647)) = true at b
  simpa [Signed] using And.intro a b

-- On a singleton, find and sinceLast return zero on a hit. The other
-- scans return one. Within any fixed mode either encoding detects a hit.
private theorem singleton_iff (mode : Scan) (a b : List Clause) (x k : Int) :
    answer mode a [x] k = answer mode b [x] k ↔ count a [x] k = count b [x] k := by
  have bit (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  cases mode <;>
    simp [answer, count, bit, show List.range 2 = [0,1] by rfl, -List.all_eq_true, -List.all_eq_false] <;>
    grind only

private theorem find_congr {xs : List Int} {p q : Int → Bool}
    (agree : ∀ x ∈ xs, p x = q x) : xs.findIdx p = xs.findIdx q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findIdx_cons, agree x (by simp), ih (fun y hy => agree y (by simp [hy]))]

private theorem flags_congr {xs : List Int} {p q : Int → Bool}
    (agree : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q ∧ xs.all p = xs.all q := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨anyEq, allEq⟩ := ih fun y hy => agree y (List.mem_cons_of_mem _ hy)
    simp only [List.any_cons, List.all_cons, agree x (by simp), anyEq, allEq, and_self]

/-- Filters with identical probe results in the same mode are aliases on
    every signed input. The agreement covers arbitrary lengths and orders. -/
theorem scan_probes_complete (mode : Scan) (a b : List Clause)
    (agree : ∀ p ∈ probes (a ++ b), answer mode a [p.1] p.2 = answer mode b [p.1] p.2)
    (xs : List Int) (k : Int) (sx : ∀ x ∈ xs, Signed x) (sk : Signed k) :
    answer mode a xs k = answer mode b xs k := by
  have counts := probes_complete a b fun p hp => (singleton_iff mode a b p.1 p.2).mp (agree p hp)
  have hit (x : Int) (hx : x ∈ xs) :
      (a.all fun c => eval c x k) = (b.all fun c => eval c x k) := by
    have eq := counts [x] k (by simpa using sx x hx) sk
    simp only [count_eq, List.countP_singleton] at eq
    grind only
  have rev := fun x (hx : x ∈ xs.reverse) => hit x (List.mem_reverse.mp hx)
  cases mode with
  | count => exact counts xs k sx sk
  | find => exact find_congr hit
  | sinceLast => exact find_congr rev
  | leading => exact find_congr fun x hx => congrArg Bool.not (hit x hx)
  | trailing => exact find_congr fun x hx => congrArg Bool.not (rev x hx)
  | lastEnd => exact congrArg (xs.length - ·) (find_congr rev)
  | anyHit => exact congrArg Bool.toNat (flags_congr hit).1
  | allHit => exact congrArg Bool.toNat (flags_congr hit).2
  | longest =>
    apply congrArg (fun ns : List Nat => ns.foldl max 0)
    apply List.map_congr_left
    intro i _
    apply find_congr
    intro x hx
    exact congrArg Bool.not (hit x (List.mem_of_mem_take (List.mem_reverse.mp hx)))

/-- Exact coverage of the singleton return comparison for a common scan. -/
theorem scan_no_mismatch_iff (mode : Scan) (a b : List Clause) :
    ((probes (a ++ b)).find? fun (x,k) =>
      some (answer mode a [x] k) != some (answer mode b [x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      answer mode a xs k = answer mode b xs k := by
  rw [List.find?_eq_none]
  constructor
  · intro h
    apply scan_probes_complete
    rintro ⟨x,k⟩ mem
    simpa using h (x,k) mem
  · intro h p mem
    obtain ⟨hx,hk⟩ := probe_signed mem
    have same := h [p.1] p.2 (by simpa using hx) hk
    cases p
    simpa using same

/-- A prefix scan stops at its first miss. Agreement with a first-hit
    search on singletons therefore requires complementary predicates.
    The joint probe clauses can be supplied in either order. -/
theorem find_leading_no_mismatch_iff (a b joint : List Clause)
    (left : ∀ c ∈ a, c ∈ joint) (right : ∀ c ∈ b, c ∈ joint) :
    ((probes joint).find? fun (x,k) =>
      some (answer .find a [x] k) != some (answer .leading b [x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      answer .find a xs k = answer .leading b xs k := by
  rw [List.find?_eq_none]
  constructor
  · intro h xs k sx sk
    apply find_congr
    intro x hx
    obtain ⟨y,j,mem,key,_,lit⟩ := representative joint x k (sx x hx) sk
    have eq : answer .find a [y] j = answer .leading b [y] j := by simpa using h (y,j) mem
    have ha := same_count a (fun c hc => eval_agrees c key (lit c (left c hc)))
    have hb := same_count b (fun c hc => eval_agrees c key (lit c (right c hc)))
    simp only [count, List.countP_singleton] at ha hb
    simp [answer, -List.all_eq_true, -List.all_eq_false] at eq
    grind only
  · rintro h ⟨x,k⟩ mem
    obtain ⟨hx,hk⟩ := probe_signed mem
    simpa using h [x] k (by simpa using hx) hk

/-- Reversal preserves singleton probes and turns the distance from the
    last hit and the length of a matching suffix into the searches above. -/
theorem since_last_trailing_no_mismatch_iff (a b joint : List Clause)
    (left : ∀ c ∈ a, c ∈ joint) (right : ∀ c ∈ b, c ∈ joint) :
    ((probes joint).find? fun (x,k) =>
      some (answer .sinceLast a [x] k) != some (answer .trailing b [x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      answer .sinceLast a xs k = answer .trailing b xs k := by
  refine (find_leading_no_mismatch_iff a b joint left right).trans ?_
  constructor
  · intro h xs k sx sk
    exact h xs.reverse k (fun x hx => sx x (List.mem_reverse.mp hx)) sk
  · intro h xs k sx sk
    simpa [answer] using h xs.reverse k (fun x hx => sx x (List.mem_reverse.mp hx)) sk

/-- Replacing the length by -1 on a miss preserves equality of results.
    Both find indices are bounded by the length of the same input. -/
private theorem index_eq_iff_find_eq (a b : List Clause) (xs : List Int) (k : Int) :
    indexAnswer a xs k = indexAnswer b xs k ↔ answer .find a xs k = answer .find b xs k := by
  have bound (cs : List Clause) : answer .find cs xs k ≤ xs.length :=
    List.findIdx_le_length (xs := xs) (p := fun x => CountWhere.matches cs x k)
  have ha := bound a
  have hb := bound b
  simp only [indexAnswer]
  split <;> split <;> omega

/-- The same finite singleton probes are complete for signed first-match
    results, including the sentinel for a missing match. -/
theorem index_no_mismatch_iff (a b : List Clause) :
    ((probes (a ++ b)).find? fun (x,k) =>
      some (indexAnswer a [x] k) != some (indexAnswer b [x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      indexAnswer a xs k = indexAnswer b xs k := by
  rw [List.find?_eq_none]
  constructor
  · intro h xs k sx sk
    apply (index_eq_iff_find_eq a b xs k).mpr
    apply scan_probes_complete .find a b _ xs k sx sk
    rintro ⟨x,j⟩ mem
    apply (index_eq_iff_find_eq a b [x] j).mp
    simpa using h (x,j) mem
  · rintro h ⟨x,k⟩ mem
    obtain ⟨hx,hk⟩ := probe_signed mem
    simpa using h [x] k (by simpa using hx) hk

/-- Subtracting one after converting the end offset to Int preserves
    the completeness of the singleton probes for last matches. -/
theorem last_index_no_mismatch_iff (a b : List Clause) :
    ((probes (a ++ b)).find? fun (x,k) =>
      some (lastIndexAnswer a [x] k) != some (lastIndexAnswer b [x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      lastIndexAnswer a xs k = lastIndexAnswer b xs k := by
  simpa [List.find?_eq_none, lastIndexAnswer, Int.ofNat_inj] using scan_no_mismatch_iff .lastEnd a b

private theorem repeated_iff (a b : List Clause) (x k : Int) :
    indexAnswer a [x,x] k = lastIndexAnswer b [x,x] k ↔
      count a [x] k = 0 ∧ count b [x] k = 0 := by
  have both (p q : Int → Bool) :
      (if [x,x].findIdx p < 2 then ([x,x].findIdx p : Int) else -1) =
        ((2 - [x,x].findIdx q : Nat) : Int) - 1 ↔ [x].countP p = 0 ∧ [x].countP q = 0 := by
    cases ha : p x <;> cases hb : q x <;> simp [List.findIdx_cons, ha, hb]
  exact both (fun y => CountWhere.matches a y k) (fun y => CountWhere.matches b y k)

/-- A repeated hit yields zero for a first search and one for a last
    search. The two can agree on every pair only if neither filter can
    match. Either order of the combined probe clauses suffices. -/
theorem first_last_no_mismatch_iff (a b joint : List Clause)
    (left : ∀ c ∈ a, c ∈ joint) (right : ∀ c ∈ b, c ∈ joint) :
    ((probes joint).find? fun (x,k) =>
      some (indexAnswer a [x,x] k) != some (lastIndexAnswer b [x,x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      indexAnswer a xs k = lastIndexAnswer b xs k := by
  rw [List.find?_eq_none]
  constructor
  · intro h xs k sx sk
    have miss (x : Int) (hx : x ∈ xs) :
        CountWhere.matches a x k = false ∧ CountWhere.matches b x k = false := by
      obtain ⟨y,j,mem,key,_,lit⟩ := representative joint x k (sx x hx) sk
      have eq : indexAnswer a [y,y] j = lastIndexAnswer b [y,y] j := by simpa using h (y,j) mem
      have zero := (repeated_iff a b y j).mp eq
      rw [← same_count a (fun c hc => eval_agrees c key (lit c (left c hc))),
          ← same_count b (fun c hc => eval_agrees c key (lit c (right c hc)))] at zero
      simpa [count, CountWhere.matches] using zero
    have first : answer .find a xs k = xs.length :=
      List.findIdx_eq_length.mpr (fun x hx => (miss x hx).1)
    have last : answer .lastEnd b xs k = 0 := by
      have rev := (List.findIdx_eq_length (xs := xs.reverse) (p := fun x => CountWhere.matches b x k)).mpr
        (fun x hx => (miss x (List.mem_reverse.mp hx)).2)
      change xs.length - xs.reverse.findIdx (fun x => CountWhere.matches b x k) = 0
      simp [rev]
    simp [indexAnswer, lastIndexAnswer, first, last]
  · rintro h ⟨x,k⟩ mem
    obtain ⟨hx,hk⟩ := probe_signed mem
    simpa using h [x,x] k (by simpa using hx) hk

/-- Singletons alone cannot distinguish existential and universal checks
    with the same filter. The empty probe makes the comparison complete
    even when the two operations are chosen independently. -/
theorem flag_no_mismatch_iff (left right : Scan) (hl : left ∈ flagScans) (hr : right ∈ flagScans)
    (a b : List Clause) :
    (answer left a [] 0 = answer right b [] 0 ∧
      ((probes (a ++ b)).find? fun (x,k) =>
        some (answer left a [x] k) != some (answer right b [x] k)) = none) ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      answer left a xs k = answer right b xs k := by
  constructor
  · rintro ⟨empty, singles⟩
    have same : left = right := by
      simp [flagScans] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> first | rfl | cases empty
    subst right
    exact (scan_no_mismatch_iff left a b).mp singles
  · intro agree
    refine ⟨agree [] 0 (by simp) (by unfold Signed; decide), List.find?_eq_none.mpr ?_⟩
    rintro ⟨x,k⟩ mem
    obtain ⟨hx,hk⟩ := probe_signed mem
    simpa using agree [x] k (by simpa using hx) hk

/-- Exact coverage of the singleton search for two custom count filters. -/
theorem no_mismatch_iff (a b : List Clause) :
    ((probes (a ++ b)).find? fun (x,k) => some (count a [x] k) != some (count b [x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k → count a xs k = count b xs k :=
  scan_no_mismatch_iff .count a b

/-- The filtered sum updates its accumulator only on a hit. A singleton
    contribution is this operation applied to an initial value of zero. -/
def addHit (cs : List Clause) (k acc x : Int) : Int :=
  if cs.all (fun c => eval c x k) then acc + x else acc

private theorem addHit_iff (a b : List Clause) (k acc x : Int) :
    addHit a k acc x = addHit b k acc x ↔ x = 0 ∨ count a [x] k = count b [x] k := by
  simp only [addHit, count_eq, List.countP_singleton]
  split <;> split <;> omega

-- A signed singleton cannot overflow a zero-initialized sum. Connect
-- the actual checked predictor to the mathematical contribution.
private theorem sum_singleton (cs : List Clause) (x k : Int) (sx : Signed x) (sk : Signed k) :
    sumAnswer? cs [x] k = some (addHit cs k 0 x) := by
  simp [sumAnswer?, guard]
  split
  next input =>
    simp [input.2, addHit, -List.all_eq_true]
    split
    · rw [ite_eq_left (by assumption)]; rfl
    · rw [ite_eq_right (by assumption)]; rfl
  next bad =>
    have test {y : Int} (sy : Signed y) : (decide (-2147483648 ≤ y) && decide (y ≤ 2147483647)) = true :=
      by simpa [Signed] using sy
    exact False.elim (bad ⟨test sk, test sx⟩)

/-- A difference at zero is invisible to the sum. For any other element
    its nonzero representative forces the filters to agree. -/
theorem sum_probes_complete (a b : List Clause)
    (agree : ∀ p ∈ probes (a ++ b), addHit a p.2 0 p.1 = addHit b p.2 0 p.1)
    (xs : List Int) (k : Int) (sx : ∀ x ∈ xs, Signed x) (sk : Signed k) (acc : Int) :
    xs.foldl (addHit a k) acc = xs.foldl (addHit b k) acc ∧
    xs.scanl (addHit a k) acc = xs.scanl (addHit b k) acc := by
  induction xs generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have step : addHit a k acc x = addHit b k acc x := by
      rw [addHit_iff]
      by_cases zero : x = 0
      · exact .inl zero
      obtain ⟨y,j,mem,nz,ha,hb⟩ := count_representative a b x k (sx x (by simp)) sk
      have hit := ((addHit_iff a b j 0 y).mp (agree (y,j) mem)).resolve_left (nz zero)
      exact .inr (ha.trans (hit.trans hb.symm))
    rw [List.foldl_cons, List.foldl_cons, List.scanl_cons, List.scanl_cons, step]
    obtain ⟨result, prefixes⟩ :=
      ih (fun y hy => sx y (List.mem_cons_of_mem _ hy)) (addHit b k acc x)
    exact ⟨result, congrArg (acc :: ·) prefixes⟩

/-- The finite comparison covers both the return value and every
    intermediate sum, including totals that exceed the signed range. -/
theorem sum_no_mismatch_iff (a b : List Clause) :
    ((probes (a ++ b)).find? fun (x,k) => sumAnswer? a [x] k != sumAnswer? b [x] k) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      xs.foldl (addHit a k) 0 = xs.foldl (addHit b k) 0 ∧
      xs.scanl (addHit a k) 0 = xs.scanl (addHit b k) 0 := by
  rw [List.find?_eq_none]
  constructor
  · intro h xs k sx sk
    apply sum_probes_complete a b _ xs k sx sk 0
    rintro ⟨x,j⟩ mem
    obtain ⟨hx,hj⟩ := probe_signed mem
    simpa [sum_singleton a x j hx hj, sum_singleton b x j hx hj] using h (x,j) mem
  · rintro h ⟨x,k⟩ mem
    obtain ⟨hx,hk⟩ := probe_signed mem
    simpa [sum_singleton a x k hx hk, sum_singleton b x k hx hk] using
      (h [x] k (by simpa using hx) hk).1

/-- Equality of the scans preserves the full filtered sum domain, even
    when an intermediate overflow would be hidden by the final sum. -/
theorem sum_domain_iff (a b : List Clause)
    (agree : ((probes (a ++ b)).find? fun (x,k) => sumAnswer? a [x] k != sumAnswer? b [x] k) = none)
    (xs : List Int) (k : Int) :
    (xs.length ≤ 2147483647 ∧ (∀ x ∈ k :: xs, Signed x) ∧ ∀ z ∈ xs.scanl (addHit a k) 0, Signed z) ↔
    (xs.length ≤ 2147483647 ∧ (∀ x ∈ k :: xs, Signed x) ∧ ∀ z ∈ xs.scanl (addHit b k) 0, Signed z) := by
  refine and_congr_right fun _ => and_congr_right fun input => ?_
  have sx := fun x (hx : x ∈ xs) => input x (List.mem_cons_of_mem _ hx)
  rw [((sum_no_mismatch_iff a b).mp agree xs k sx (input k (by simp))).2]

-- A named search counts the prefix preceding its stopping point. This
-- equality requires a sorted list, unlike the corresponding count.
private theorem prefix_count (xs : List Int) (sorted : xs.Pairwise (· ≤ ·))
    (take stop : Int → Bool)
    (partition : ∀ x, take x = true ↔ stop x ≠ true)
    (mono : ∀ x y, x ≤ y → stop x = true → stop y = true) :
    xs.findIdx stop = xs.countP take := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : stop x = true
    · have rest : xs.countP take = 0 :=
        List.countP_eq_zero.mpr fun y hy => by
          rw [partition]
          exact fun ne => ne (mono x y (head y hy) h)
      simp [List.findIdx_cons, h, partition, rest]
    · simp [List.findIdx_cons, h, ih tail, partition]

private def asClause (kind : Kind) : Clause :=
  ⟨match kind with
    | .equal => .eq
    | .ne => .ne
    | .lt | .lower => .lt
    | .le | .upper => .le
    | .gt => .gt
    | .ge => .ge, .key⟩

private theorem named_count (kind : Kind) (xs : List Int) (key : Int)
    (admitted : predict xs key kind ≠ none) :
    predict xs key kind = some (count [asClause kind] xs key) := by
  cases kind <;> simp [asClause, count_eq, eval] <;> try rfl
  · by_cases sorted : xs.Pairwise (· ≤ ·)
    · simp [predict, guard, sorted, show Kind.lower.sorted = true by rfl]
      apply prefix_count xs sorted <;> intros <;> simp_all only [ne_eq, decide_eq_true_eq] <;> omega
    · simp [predict, guard, sorted, show Kind.lower.sorted = true by rfl] at admitted
  · by_cases sorted : xs.Pairwise (· ≤ ·)
    · simp [predict, guard, sorted, show Kind.upper.sorted = true by rfl]
      apply prefix_count xs sorted <;> intros <;> simp_all only [ne_eq, decide_eq_true_eq] <;> omega
    · simp [predict, guard, sorted, show Kind.upper.sorted = true by rfl] at admitted

private theorem singleton_admitted (kind : Kind) (x k : Int) :
    predict [x] k kind ≠ none := by
  simp [predict, guard]

/-- A named query contributes no literal thresholds. On the common
    domain its return is one comparison against the key, so exactly the
    custom filter's probe list suffices. Domain changes remain separate. -/
theorem mixed_no_mismatch_iff (kind : Kind) (cs : List Clause) :
    ((probes cs).find? fun (x,k) => predict [x] k kind != some (count cs [x] k)) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      predict xs k kind ≠ none → predict xs k kind = some (count cs xs k) := by
  rw [List.find?_eq_none]
  constructor
  · intro h xs k sx sk admitted
    rw [named_count kind xs k admitted]
    apply congrArg some
    apply probes_complete _ _ _ xs k sx sk
    have same : probes ([asClause kind] ++ cs) = probes cs := by
      simp [probes, asClause]
    rw [same]
    rintro ⟨x,j⟩ mem
    have eq := h (x,j) mem
    simpa [named_count kind [x] j (singleton_admitted kind x j)] using eq
  · rintro h ⟨x,k⟩ mem
    obtain ⟨hx,hk⟩ := probe_signed mem
    have eq := h [x] k (by simpa using hx) hk (singleton_admitted kind x k)
    simp [eq]

theorem mixed_reverse_no_mismatch_iff (cs : List Clause) (kind : Kind) :
    ((probes cs).find? fun (x,k) => some (count cs [x] k) != predict [x] k kind) = none ↔
    ∀ (xs : List Int) (k : Int), (∀ x ∈ xs, Signed x) → Signed k →
      predict xs k kind ≠ none → predict xs k kind = some (count cs xs k) := by
  rw [← mixed_no_mismatch_iff, List.find?_eq_none, List.find?_eq_none]
  exact forall_congr' fun (x,k) => by simp only [bne_comm]

end Theseus.Terminal.Query.CountWhere.Coverage
