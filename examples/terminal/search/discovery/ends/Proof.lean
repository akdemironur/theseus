import Model
import Theseus.Interface.View
import Theseus.Interface.Learn

namespace App
open Theseus.Induction

def probes := crossRuns scan [⟨[7,4,4,7],7⟩, ⟨[4,4,7,7],7⟩] 4

def locals (q : Input) (w : Head) :=
  (w,q.data.length,q.key,objective q.data q.key,q.data[w.lo]?)

cpp_check_view lost for scan observing locals on probes

def unread (q : Input) (w : Head) := objective ((q.data.take w.hi).drop w.lo) q.key

def measures : List (Measure Input Head) := [
  ⟨"count", fun _ w => w.count⟩,
  ⟨"total", fun q _ => objective q.data q.key⟩,
  ⟨"unread", unread⟩]

cpp_learn_invariant learned for scan requiring bounds from measures on probes limit 2000 with_sums

example : Learn.NoConjunction scan bounds measures := learned.impossible
example : Learn.RulesOut scan bounds (withSums measures) 1 := learned.lower

-- Generalization
open Theseus.Framework.Buffer.Scalar

/-- The annotation used by automatic scalar inference counts matches in
the two consumed parts, with no accumulator coordinate. -/
def consumed (q : Input) (w : Head) :=
  objective (q.data.take w.lo ++ q.data.drop w.hi) q.key

theorem splitCount (q : Input) (w : Head) (le : w.lo ≤ w.hi) :
    objective q.data q.key = consumed q w + unread q w := by
  unfold objective consumed unread
  have split (xs : List Int) (i : Nat) :
      (xs.take i).count q.key + (xs.drop i).count q.key = xs.count q.key := by
    rw [← List.count_append, List.take_append_drop]
  have inner := split (q.data.take w.hi) w.lo
  rw [List.take_take, Nat.min_eq_left le] at inner
  have outer := split q.data w.hi
  simp only [objective, List.count_append]
  omega

theorem learned_iff (q : Input) (w : Head) :
    learned q w ↔ bounds q w ∧ w.count = consumed q w := by
  rw [learned.spec]
  apply and_congr_right
  intro h
  rw [splitCount _ _ (of_decide_eq_true h).1, Nat.add_right_cancel_iff, eq_comm]

/-- The learner only saw the preferHit policy. The same definition works
for every way of choosing an endpoint, even one based on the whole input. -/
theorem everyPolicy (left : Policy) : Valid (sweep left) learned := by
  constructor
  · intro q _
    simp [learned_iff, bounds, sweep, consumed, objective]
  · intro q w _ prior guard
    have lt : w.lo < w.hi := of_decide_eq_true guard
    obtain ⟨legal,eq⟩ := (learned_iff q w).mp prior
    have inside := of_decide_eq_true legal
    have front : w.lo < q.data.length := by omega
    have back : w.hi-1 < q.data.length := by omega
    rw [learned_iff]
    constructor
    · apply decide_eq_true
      simp only [sweep, advance, hit]
      split <;> dsimp <;> split <;> omega
    · rw [show (sweep left).next = advance left from rfl]
      unfold advance
      split
      · simp only [hit, List.getElem?_eq_getElem front, Option.some.injEq, eq,
          consumed, objective, List.count_eq_countP]
        rw [countOutsideLeft _ _ _ front]
        simp
      · simp only [hit, List.getElem?_eq_getElem back, Option.some.injEq, eq,
          consumed, objective, List.count_eq_countP]
        rw [countOutsideRight _ _ _ (by omega) inside.2.1]
        simp
  · intro q w _ prior done
    obtain ⟨legal,eq⟩ := (learned_iff q w).mp prior
    have le := (of_decide_eq_true legal).1
    have ge : ¬ w.lo < w.hi := of_decide_eq_false done
    apply decide_eq_true
    simpa only [consumed, show w.lo = w.hi by omega, List.take_append_drop] using eq

theorem laws : Valid scan learned := everyPolicy preferHit
theorem result : Claim program := viaInvariant learned learned.safe laws

end App
