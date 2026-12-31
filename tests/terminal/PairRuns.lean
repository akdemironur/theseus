import Theseus.Framework.ScalarRunLength
import Theseus.Terminal.QueryExamples

/-! The six longest contiguous runs use a single shortest example.
    The lower bound counts matching adjacent pairs, then converts back
    to the number of elements in the sample. -/
namespace Theseus.Terminal.Query.PairRuns

open Theseus.Framework.Buffer.Scalar
open CountWhere (Op)

private abbrev Pair := Int × Int

private def hits (op : Op) (e : Pair) : Bool :=
  match op with
  | .eq => decide (e.2 = e.1)
  | .ne => decide (e.2 ≠ e.1)
  | .gt => decide (e.2 > e.1)
  | .lt => decide (e.2 < e.1)
  | .ge => decide (e.2 ≥ e.1)
  | .le => decide (e.2 ≤ e.1)

private def run (es : List Pair) (op : Op) := longestRun es (hits op)

/-- Otherwise a matching infix for one predicate would work for the other. -/
private theorem differ {es : List Pair} {a b : Op} (h : run es a ≠ run es b) :
    ∃ e ∈ es, hits a e ≠ hits b e := by
  apply Classical.byContradiction
  intro no
  have eq (e) (he : e ∈ es) : hits a e = hits b e := by
    exact Classical.byContradiction (fun bad => no ⟨e,he,bad⟩)
  apply h
  apply Nat.le_antisymm
  · obtain ⟨ys,sub,size,good⟩ := (longestRun_spec es (hits a) _).mp (Nat.le_refl _)
    exact (longestRun_spec es (hits b) _).mpr ⟨ys,sub,size,fun e he =>
      (eq e (sub.mem he)) ▸ good e he⟩
  · obtain ⟨ys,sub,size,good⟩ := (longestRun_spec es (hits b) _).mp (Nat.le_refl _)
    exact (longestRun_spec es (hits a) _).mpr ⟨ys,sub,size,fun e he =>
      (eq e (sub.mem he)).symm ▸ good e he⟩

private theorem positive {es : List Pair} {op : Op} (e : Pair) (he : e ∈ es)
    (hit : hits op e) : 0 < run es op := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp he
  exact (longestRun_spec _ _ 1).mpr ⟨[e], ⟨s,t,by simp⟩, rfl, by simp [hit]⟩

private theorem bound (es : List Pair) (op : Op) : run es op ≤ es.countP (hits op) := by
  obtain ⟨ys,⟨s,t,h⟩,size,good⟩ := (longestRun_spec es (hits op) _).mp (Nat.le_refl _)
  unfold run
  rw [← size, ← h, List.countP_append, List.countP_append, List.countP_eq_length.mpr good]
  omega

/-- If a predicate accepts both endpoints and rejects an interior pair,
    no single matching run can contain every hit. -/
private theorem gap (es : List Pair) (op : Op) (ne : es ≠ [])
    (first : hits op (es.head ne)) (last : hits op (es.getLast ne))
    (miss : ∃ e ∈ es, ¬hits op e) : run es op < es.countP (hits op) := by
  obtain ⟨ys,⟨s,t,rfl⟩,size,good⟩ := (longestRun_spec es (hits op) _).mp (Nat.le_refl _)
  unfold run
  rw [← size, List.countP_append, List.countP_append, List.countP_eq_length.mpr good]
  by_cases left : s ≠ []
  · have h : s ++ ys ≠ [] := by simp [left]
    rw [List.head_append_of_ne_nil h, List.head_append_of_ne_nil left] at first
    have := List.countP_pos_iff.mpr ⟨_,List.head_mem left,first⟩
    omega
  by_cases right : t ≠ []
  · rw [List.getLast_append_of_ne_nil ne right] at last
    have := List.countP_pos_iff.mpr ⟨_,List.getLast_mem right,last⟩
    omega
  simp at left right
  obtain ⟨e,h,bad⟩ := miss
  exact absurd (good e (by simpa [left,right] using h)) bad

/-- Six different positive run lengths sum to at least 1 + … + 6. -/
private theorem six (ns : List Nat) (len : ns.length = 6) (unique : ns.Nodup)
    (pos : ∀ n ∈ ns, 0 < n) : 21 ≤ ns.sum := by
  let le := fun x y : Nat => decide (x ≤ y)
  have perm := List.mergeSort_perm ns le
  have sorted : (ns.mergeSort le).Pairwise (· ≤ ·) := by
    simpa [le] using List.pairwise_mergeSort (le := le)
      (by simp [le]; omega) (by simp [le]; omega) ns
  have strict : (ns.mergeSort le).Pairwise (· < ·) :=
    (sorted.and (List.nodup_iff_pairwise_ne.mp (perm.nodup_iff.mpr unique))).imp
      (fun h => Nat.lt_of_le_of_ne h.1 h.2)
  have sum : (ns.mergeSort le).sum = ns.sum := by
    rw [List.sum_eq_foldr, List.sum_eq_foldr]
    exact perm.foldr_eq' (f := (· + ·)) (fun x _ y _ z => by omega) 0
  rw [← sum]
  have size := perm.length_eq.trans len
  have positive : ∀ n ∈ ns.mergeSort le, 0 < n := fun n h => pos n (perm.mem_iff.mp h)
  suffices ∀ s : List Nat, s.Pairwise (· < ·) → ∀ k : Nat, (∀ n ∈ s, k < n) →
      s.length * (s.length + 1 + 2*k) ≤ 2 * s.sum by
    have lower := this _ strict 0 positive
    rw [size] at lower
    omega
  intro s
  induction s with
  | nil => simp
  | cons x xs ih =>
    intro order k h
    obtain ⟨larger,tail⟩ := List.pairwise_cons.mp order
    have bound := ih tail x larger
    have hk := h x (by simp)
    have step := Nat.mul_le_mul_left xs.length hk
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul,
      Nat.mul_succ, Nat.mul_left_comm xs.length 2] at bound step ⊢
    omega

private theorem total (es : List Pair) :
    let n := fun op => es.countP (hits op)
    n .gt + n .lt + n .eq + n .ne + n .ge + n .le = 3 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, List.length_cons, hits, decide_eq_true_eq]
    grind [hits]

private def lengths (es : List Pair) : List Nat :=
  [run es .gt, run es .lt, run es .eq, run es .ne, run es .ge, run es .le]

/-- Each pair matches three of the six comparisons. A separating input
    needs a rise, a fall and a tie. One of those three occurs strictly
    inside the input, splitting the run for its complement. -/
private theorem lower (es : List Pair) (unique : (lengths es).Nodup) : 8 ≤ es.length := by
  have contrast : run es .gt ≠ run es .ne ∧ run es .lt ≠ run es .ne ∧ run es .gt ≠ run es .ge := by
    simp [lengths] at unique
    grind
  obtain ⟨x,hx,fall⟩ := differ contrast.1
  obtain ⟨y,hy,rise⟩ := differ contrast.2.1
  obtain ⟨z,hz,tie⟩ := differ contrast.2.2
  have lt : x.2 < x.1 := by simp [hits] at fall; omega
  have gt : y.2 > y.1 := by simp [hits] at rise; omega
  have eq : z.2 = z.1 := by simp [hits] at tie; omega
  have minSum := six (lengths es) rfl unique (by
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
    · apply positive y hy; simp [hits,gt]
    · apply positive x hx; simp [hits,lt]
    · apply positive z hz; simp [hits,eq]
    · apply positive y hy; simp [hits]; omega
    · apply positive z hz; simp [hits,eq]
    · apply positive z hz; simp [hits,eq])
  have nonempty : es ≠ [] := by intro e; simp [e] at hx
  let a := es.head nonempty
  let b := es.getLast nonempty
  have endpoints :
      (a.2 ≠ a.1 ∧ b.2 ≠ b.1) ∨ (a.2 ≥ a.1 ∧ b.2 ≥ b.1) ∨ (a.2 ≤ a.1 ∧ b.2 ≤ b.1) := by
    omega
  have separated :
      run es .ne < es.countP (hits .ne) ∨ run es .ge < es.countP (hits .ge) ∨
      run es .le < es.countP (hits .le) := by
    rcases endpoints with h|h|h
    · left
      apply gap es .ne nonempty (decide_eq_true h.1) (decide_eq_true h.2)
      exact ⟨z,hz,by simp [hits,eq]⟩
    · right; left
      apply gap es .ge nonempty (decide_eq_true h.1) (decide_eq_true h.2)
      exact ⟨x,hx,by simp [hits]; omega⟩
    · right; right
      apply gap es .le nonempty (decide_eq_true h.1) (decide_eq_true h.2)
      exact ⟨y,hy,by simp [hits]; omega⟩
  simp [lengths] at minSum
  have all := total es
  dsimp only at all
  have hgt := bound es .gt
  have hlt := bound es .lt
  have heq := bound es .eq
  have hne := bound es .ne
  have hge := bound es .ge
  have hle := bound es .le
  omega

-- Pin the emitted objective, in particular which operand comes first.
#guard pairRunModes.map Operation.objective == ([">","<","=","≠","≥","≤"].map fun op =>
  "if xs.isEmpty then 0 else ((List.range ((xs.zip xs.tail).length + 1)).map fun i => " ++
    s!"((xs.zip xs.tail).take i).reverse.findIdx (fun pair => !(decide (pair.2 {op} pair.1)))).foldl max 0 + 1")

/-- The predictor agrees with the mathematical objective for every
    signed input. The shared key is ignored for unseeded runs. -/
private theorem answer_eq (op : Op) (xs : List Int) (key : Int) :
    (Operation.pairRun op).answer xs key =
      some ((longestPairRun xs (hits op)) : Int) := by
  have h : (fun e : Pair => CountWhere.matches [⟨op,.key⟩] e.2 e.1) = hits op := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [CountWhere.matches, List.all_cons, List.all_nil, Bool.and_true]
    cases op with
    | eq => change (e.2 == e.1) = true ↔ decide (e.2 = e.1) = true; simp
    | ne => change (e.2 != e.1) = true ↔ decide (e.2 ≠ e.1) = true; simp
    | lt | le | gt | ge => rfl
  rw [← h]
  rfl

example (op : Op) (x key : Int) :
    (Operation.pairRun op).answer [] key = some 0 ∧
    (Operation.pairRun op).answer [x] key = some 1 := ⟨rfl,rfl⟩

-- The longest nondecreasing run can start after the first inversion.
example :
    let xs := [3,1,2,2]
    (Operation.adjacent .gt true).answer xs 0 = some 1 ∧
    (Operation.pairCount .ge).answer xs 0 = some 2 ∧
    (Operation.pairRun .ge).answer xs 0 = some 3 := by
  decide

theorem pair_run_question_separates :
    let answers := pairRunModes.map fun op => op.answer pairRunProbe 0
    pairRunProbe.length = 9 ∧ answers.Nodup ∧
      answers = [some 3, some 2, some 5, some 4, some 7, some 6] := by
  decide

theorem pair_run_question_minimal (xs : List Int)
    (separates : (pairRunModes.map fun op => op.answer xs 0).Nodup) :
    9 ≤ xs.length := by
  cases xs with
  | nil => exact absurd separates (by decide)
  | cons x xs =>
    have distinct : (lengths ((x :: xs).zip xs)).Nodup := by
      simpa [pairRunModes, answer_eq, lengths, run, longestPairRun, Int.ofNat_inj] using separates
    have h := lower _ distinct
    simp only [List.length_zip, List.length_cons] at h ⊢
    omega

end Theseus.Terminal.Query.PairRuns
