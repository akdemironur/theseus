import Summary
import Theseus.Interface.View
import Theseus.Interface.Learn
import Theseus.Interface.Queries

namespace App
open Theseus.Induction

def twins := crossRuns scan [⟨[7,4,4,7],7⟩, ⟨[4,4,7,7],7⟩] 4

structure Snapshot where
  size : Nat
  key : Int
  expected : Nat
  i : Nat
  count : Nat
  current : Option Int
  deriving DecidableEq, Hashable, Lean.ToJson

/-- Give the agent the answer and even the next element, in addition to
all scalar locals. No restriction on how it combines this information. -/
def locals (q : Input) (w : Head) : Snapshot :=
  ⟨q.data.length, q.key, objective q.data q.key, w.i, w.count, q.data[w.i]?⟩

cpp_check_view lost for scan observing locals on twins

example (j) (ok : Valid scan j) : ¬ Visible locals j := lost j ok

example (j) (ok : Valid scan j) :
    j ⟨[7,4,4,7],7⟩ ⟨1,1⟩ = true ∧ j ⟨[4,4,7,7],7⟩ ⟨1,1⟩ = false :=
  lost.pair j ok

def counters : List (Measure Input Head) :=
  [⟨"count", fun _ w => w.count⟩, ⟨"i", fun _ w => w.i⟩]

def measures := counters ++
  segments "matches" Input.data (fun q xs => objective xs q.key) counters

cpp_learn_invariant learned for scan requiring bounds from measures on twins limit 2000

example : Learn.RulesOut scan bounds measures 1 := learned.lower
/-- An agent can also reason from the unread suffix. All three numbers
are available, but simply ordering them loses the conservation law. -/
def remaining : List (Measure Input Head) := [
  ⟨"count", fun _ w => w.count⟩,
  ⟨"total", fun q _ => objective q.data q.key⟩,
  ⟨"unread", fun q w => objective (q.data.drop w.i) q.key⟩]

cpp_learn_invariant residual for scan requiring bounds from remaining on twins limit 2000 with_sums
example : Learn.NoConjunction scan bounds remaining := residual.impossible

/- At fixed length n, grant the locals and the final answer for free.
Each extra question asks whether one input element matches the key. -/
def fixed (n : Nat) : Problem Input Head :=
  { scan with allowed := fun q => scan.allowed q && decide (q.data.length = n) }

def six := fixed 6
def info (q : Input) (w : Head) := (w,q.key,objective q.data q.key)

def cells (n : Nat) : List (Measure Input Head) :=
  (List.range n).map fun i =>
    ⟨s!"hit[{i}]",fun q _ => if q.data[i]? = some q.key then 1 else 0⟩

def flags := cells 6
def reference : Input := ⟨[7,7,7,4,4,4],7⟩
def swaps := (List.range 3).flatMap fun i =>
  (List.range 3).map fun j =>
    {reference with data := (reference.data.set i 4).set (3+j) 7}

cpp_query_bound cost for six observing info from flags at reference after 3 on swaps fuel 3 limit 256

example (plan) (ok : Valid six (Queries.eval info flags plan)) :
    3 ≤ (Queries.reads info flags plan reference ⟨3,3⟩).length := cost plan ok

-- Generalization
open Queries

/-- The forced-head property also applies to the model restricted to a
single length. This proof uses no correctness theorem for the program. -/
theorem fixed_at {n : Nat} {j : Inv} (ok : Valid (fixed n) j)
    (q : Input) (len : q.data.length = n) (fits : n ≤ 2147483647)
    (i : Nat) (le : i ≤ n) :
    j q ⟨i,i⟩ ↔ i = objective (q.data.take i) q.key := by
  let c : Cursor (fixed n) := ⟨Head.i,fun x => x.data.length,fun _ => rfl,
    fun _ _ => decide_eq_true_iff,fun _ _ _ => rfl⟩
  have rev : c.Cancellable := by
    constructor
    · intro x s t hx
      exact cancellable.cancel x s t (Bool.and_eq_true _ _ |>.mp hx).1
    · intro x s t hx
      exact cancellable.unique x s t (Bool.and_eq_true _ _ |>.mp hx).1
  have legal : (fixed n).allowed q := by simp [fixed, scan, allowed, len, fits]
  have same (k : Nat) : position (fixed n) q k = position scan q k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [position, position, ih]; rfl
  have cut : i ≤ q.data.length := by omega
  have iff := c.forced rev ok q legal ⟨i,i⟩ cut
  change _ ↔ (⟨i,i⟩ : Head) = position (fixed n) q i at iff
  simpa only [same, position_eq _ _ cut, Head.mk.injEq, true_and] using iff

def hardest (a b : Nat) : Input := ⟨List.replicate a 7 ++ List.replicate b 4,7⟩

/-- At the cut between a hits and b misses, swapping any two opposite
items preserves the total. A valid strategy must inspect an entire side. -/
theorem wholeSide (a b : Nat) (fits : a+b ≤ 2147483647)
    (plan) (ok : Valid (fixed (a+b)) (eval info (cells (a+b)) plan)) :
    let seen := reads info (cells (a+b)) plan (hardest a b) ⟨a,a⟩
    List.range a ⊆ seen ∨ List.range' a b ⊆ seen := by
  intro seen
  let left := List.replicate a (7 : Int)
  let right := List.replicate b (4 : Int)
  let x := hardest a b
  let w : Head := ⟨a,a⟩
  have good : eval info (cells (a+b)) plan x w := by
    apply (fixed_at ok x (by simp [x, hardest]) fits a (by omega)).mpr
    simp [x, hardest, objective]
  by_cases allLeft : List.range a ⊆ seen
  · exact Or.inl allLeft
  right
  obtain ⟨i,hi,miss⟩ : ∃ i ∈ List.range a, i ∉ seen :=
    Classical.byContradiction fun no => allLeft fun {i} hi =>
      Classical.byContradiction fun miss => no ⟨i,hi,miss⟩
  rw [List.mem_range] at hi
  intro k hk
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hk
  simp only [Nat.one_mul]
  apply Classical.byContradiction; intro skip
  let y : Input := ⟨left.set i 4 ++ right.set j 7,7⟩
  have il : i < left.length := by simpa [left]
  have jr : j < right.length := by simpa [right]
  have before : (left.set i 4).count 7 = a-1 := by
    rw [List.count_set il]
    simp [left]
  have after : (right.set j 7).count 7 = 1 := by
    rw [List.count_set jr]
    simp [right, List.count_replicate]
  have free : info x w = info y w := by
    simp only [info, x, hardest, y, objective, List.count_append, before, after]
    simp [List.count_replicate]; omega
  have same : ∀ t ∈ seen, valueAt (cells (a+b)) x w t = valueAt (cells (a+b)) y w t := by
    intro t use
    have pair : x.data[t]? = y.data[t]? := by
      change (left ++ right)[t]? = (left.set i 4 ++ right.set j 7)[t]?
      by_cases h : t < a
      · rw [List.getElem?_append_left (by simpa [left]),
          List.getElem?_append_left (by simpa [left]), List.getElem?_set_ne]
        rintro rfl; contradiction
      rw [List.getElem?_append_right (by simp [left]; omega),
        List.getElem?_append_right (by simp [left]; omega), List.length_set, List.getElem?_set_ne]
      intro e
      have : t = a+j := by simp [left] at e; omega
      exact skip (this ▸ use)
    by_cases h : t < a+b
    · simp [valueAt, cells, h, pair, show x.key = y.key by rfl]
    simp [valueAt, cells, List.getElem?_eq_none (by simp; omega :
      (List.range (a+b)).length ≤ t)]
  have accepted : eval info (cells (a+b)) plan y w := by
    unfold eval
    rw [← free, ← Plan.agree _ _ _ same]
    exact good
  have fact := (fixed_at ok y (by simp [y, left, right]) fits a (by omega)).mp accepted
  have len : (left.set i 4).length = a := by simp [left]
  change a = ((left.set i 4 ++ right.set j 7).take a).count 7 at fact
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), before] at fact
  omega

theorem lowerBound (a b : Nat) (fits : a+b ≤ 2147483647)
    (plan) (ok : Valid (fixed (a+b)) (eval info (cells (a+b)) plan)) :
    min a b ≤ (reads info (cells (a+b)) plan (hardest a b) ⟨a,a⟩).length := by
  rcases wholeSide a b fits plan ok with h|h
  · have bound := List.nodup_range.length_le_of_subset h
    rw [List.length_range] at bound
    omega
  · have bound := (List.nodup_range' 1).length_le_of_subset h
    rw [List.length_range'] at bound
    omega

theorem exactAt (q : Input) (w : Head) :
    learned q w ↔ w.i ≤ q.data.length ∧ w = position scan q w.i := by
  rcases w with ⟨i,v⟩
  have small : objective (q.data.take i) q.key ≤ i :=
    Theseus.Framework.Buffer.Scalar.countPrefix q.data q.key i
  simp [learned.spec, bounds]
  by_cases h : i ≤ q.data.length
  · rw [position_eq _ _ h]
    simp only [Head.mk.injEq]
    exact ⟨fun h => ⟨h.1.2, trivial, h.2⟩, fun ⟨le, _, e⟩ => ⟨⟨e.symm ▸ small, le⟩, e⟩⟩
  · simp [h]

/-- Every valid invariant agrees with the discovered one at all legal cuts.
This statement takes validity of an arbitrary candidate as its only proof input. -/
theorem mandatory (j : Inv) (ok : Valid scan j) (q : Input) (hq : scan.allowed q)
    (w : Head) (hi : w.i ≤ q.data.length) : j q w = learned q w := by
  apply Bool.eq_iff_iff.mpr
  rw [cursor.forced cancellable ok q hq w hi, exactAt, and_iff_right hi]
  rfl

/-- The machine-checked candidate is the one used for the imported program. -/
theorem laws : Valid scan learned := by
  refine cursor.realize (fun q w _ => exactAt q w) ?_
  intro q _
  change scan.post q (position scan q q.data.length)
  rw [position_eq _ _ (Nat.le_refl _)]
  simp [scan]

theorem residual_eq : residual = learned := by
  funext q w
  apply Bool.eq_iff_iff.mpr
  rw [residual.spec, learned.spec]
  have partition : objective q.data q.key =
      objective (q.data.take w.i) q.key + objective (q.data.drop w.i) q.key := by
    simp only [objective, ← List.count_append, List.take_append_drop]
  rw [partition, Nat.add_right_cancel_iff]
  exact and_congr_right fun _ => eq_comm

theorem fromSuffix : Claim program :=
  viaInvariant residual residual.safe (by rw [residual_eq]; exact laws)

/-- Read a contiguous range. The accumulator starts at a supplied value. -/
def tally (start width value goal : Nat) : Plan :=
  match width with
  | 0 => .done (decide (value = goal))
  | n+1 => .ask start fun bit => tally (start+1) n (value+bit) goal

theorem tally_spec (q : Input) (w : Head) (i width acc goal : Nat)
    (h : i+width ≤ q.data.length) :
    let r := (tally i width acc goal).run (valueAt (cells q.data.length) q w)
    (r.1 ↔ acc + objective (q.data.take (i+width)) q.key =
        goal + objective (q.data.take i) q.key) ∧ r.2.length = width := by
  induction width generalizing i acc with
  | zero => simp [tally, Plan.run]
  | succ n ih =>
    have lt : i < q.data.length := by omega
    have read : valueAt (cells q.data.length) q w i =
        if q.data[i] = q.key then 1 else 0 := by
      simp [valueAt, cells, lt]
    have step : objective (q.data.take (i+1)) q.key =
        objective (q.data.take i) q.key + (if q.data[i] = q.key then 1 else 0) :=
      Theseus.Framework.Buffer.Scalar.countStep _ _ lt
    simp only [tally, Plan.run, read, List.length_cons, Nat.succ.injEq]
    obtain ⟨ok,len⟩ := ih (i+1) (acc + if q.data[i] = q.key then 1 else 0) (by omega)
    rw [show i+1+n = i+(n+1) by omega, step] at ok
    exact ⟨ok.trans (by omega), len⟩

/-- Use whichever side of the cut is shorter. The suffix branch tests
the second learned law. The prefix branch tests the first. -/
def cheaper (n : Nat) : Head × Int × Nat → Plan
  | (w,_,total) =>
    if w.count ≤ w.i ∧ w.i ≤ n then
      if w.i ≤ n-w.i then tally 0 w.i 0 w.count else tally w.i (n-w.i) w.count total
    else .done false

theorem cheaper_spec (q : Input) (w : Head) :
    (eval info (cells q.data.length) (cheaper q.data.length) q w ↔ learned q w) ∧
    (reads info (cells q.data.length) (cheaper q.data.length) q w).length ≤
      min w.i (q.data.length-w.i) := by
  dsimp only [eval, reads, info]
  simp only [cheaper, learned.spec, bounds, decide_eq_true_eq]
  by_cases legal : w.count ≤ w.i ∧ w.i ≤ q.data.length
  · rw [ite_eq_left legal, and_iff_right legal]
    by_cases left : w.i ≤ q.data.length - w.i
    · rw [ite_eq_left left]
      have result := tally_spec q w 0 w.i 0 w.count (by omega)
      rw [result.1, result.2, Nat.zero_add, Nat.zero_add,
        show objective (q.data.take 0) q.key = 0 from rfl]
      constructor <;> omega
    · rw [ite_eq_right left]
      have result := tally_spec q w w.i (q.data.length-w.i) w.count (objective q.data q.key)
        (by omega)
      rw [Nat.add_sub_of_le legal.2, List.take_length] at result
      rw [result.1, result.2]
      constructor <;> omega
  · rw [ite_eq_right legal]
    simp only [Plan.run, Bool.false_eq_true, false_iff, not_and, List.length_nil, Nat.zero_le,
      and_true]
    exact fun h => (legal h).elim

theorem cheaper_valid (n : Nat) : Valid (fixed n) (eval info (cells n) (cheaper n)) := by
  have agrees (x : Input) (s : Head) (h : (fixed n).allowed x) :
      eval info (cells n) (cheaper n) x s ↔ learned x s := by
    have e : x.data.length = n := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
    subst n
    exact (cheaper_spec x s).1
  constructor
  · intro q h
    exact (agrees _ _ h).mpr (laws.entry _ (Bool.and_eq_true _ _ |>.mp h).1)
  · intro q w h prior guard
    exact (agrees _ _ h).mpr
      (laws.step _ _ (Bool.and_eq_true _ _ |>.mp h).1 ((agrees _ _ h).mp prior) guard)
  · intro q w h prior done
    exact laws.exit _ _ (Bool.and_eq_true _ _ |>.mp h).1 ((agrees _ _ h).mp prior) done

theorem tight : (reads info flags (cheaper 6) reference ⟨3,3⟩).length = 3 :=
  Nat.le_antisymm (cheaper_spec reference ⟨3,3⟩).2 (cost _ (cheaper_valid 6))

/-- Exact worst-case cost at every legal cut. The witness is the input
with all hits before the cut and all misses after it. -/
theorem optimal (a b : Nat) (fits : a+b ≤ 2147483647) :
    (reads info (cells (a+b)) (cheaper (a+b)) (hardest a b) ⟨a,a⟩).length = min a b := by
  have upper := (cheaper_spec (hardest a b) ⟨a,a⟩).2
  rw [show (hardest a b).data.length = a+b by simp [hardest]] at upper
  exact Nat.le_antisymm (by simpa only [Nat.add_sub_cancel_left] using upper)
    (lowerBound a b fits _ (cheaper_valid _))

theorem result : Claim program := viaInvariant learned learned.safe laws
end App
