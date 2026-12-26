import Summary
import Theseus.Interface.View
import Theseus.Interface.Learn

namespace App
open Theseus.Induction

def heads (q : Input) : List (Input × Head) :=
  (List.range (q.data.length + 1)).flatMap fun i =>
    (List.range (i+1)).map fun c => (q, ⟨i,c⟩)

def twins := heads ⟨[7,4,4,7],7⟩ ++ heads ⟨[4,4,7,7],7⟩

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

-- Generalization
theorem learned_eq (q : Input) (w : Head) : learned q w =
    (bounds q w && decide (w.count = objective (q.data.take w.i) q.key)) := by
  change (_ && (_ && true)) = _
  rw [Bool.and_true]
  rfl

theorem exactAt (q : Input) (w : Head) :
    learned q w ↔ w.i ≤ q.data.length ∧ w = position scan q w.i := by
  rcases w with ⟨i,v⟩
  have small : objective (q.data.take i) q.key ≤ i :=
    Theseus.Framework.Buffer.Scalar.countPrefix q.data q.key i
  simp [learned_eq, bounds]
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
  rw [learned_eq]
  change (bounds q w && (decide (objective q.data q.key =
    w.count + objective (q.data.drop w.i) q.key) && true)) = _
  have partition : objective q.data q.key =
      objective (q.data.take w.i) q.key + objective (q.data.drop w.i) q.key := by
    simp only [objective, ← List.count_append, List.take_append_drop]
  rw [partition, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_right_cancel_iff]
  exact and_congr_right fun _ => eq_comm

theorem fromSuffix : Claim program :=
  viaInvariant residual residual.safe (by rw [residual_eq]; exact laws)

theorem result : Claim program := viaInvariant learned learned.safe laws
end App
