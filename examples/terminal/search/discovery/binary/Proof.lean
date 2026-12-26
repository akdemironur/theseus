import Model
import Theseus.Interface.View
import Theseus.Interface.Learn

namespace App
open Theseus.Induction

def heads (q : Input) : List (Input × Head) :=
  (List.range (q.data.length+1)).flatMap fun hi =>
    (List.range (hi+1)).flatMap fun lo =>
      (List.range q.data.length).map fun mid => (q,⟨lo,hi,mid⟩)

def probes := heads ⟨[1,3,5],3⟩ ++ heads ⟨[1,2,5],3⟩

def leftOnly (q : Input) (w : Head) := (w, decide (w.lo ≤ answer q.key q.data))
def rightOnly (q : Input) (w : Head) := (w, decide (answer q.key q.data ≤ w.hi))

cpp_check_view needRight for search observing leftOnly on probes
cpp_check_view needLeft for search observing rightOnly on probes

def fields : List (Measure Input Head) :=
  [⟨"lo", fun _ w => w.lo⟩, ⟨"hi", fun _ w => w.hi⟩, ⟨"mid", fun _ w => w.mid⟩,
   ⟨"answer", fun q _ => answer q.key q.data⟩]

cpp_learn_invariant learned for search requiring bounds from fields on probes limit 2000

example : Learn.RulesOut search bounds fields 2 := learned.lower

-- Generalization
theorem learned_iff (q : Input) (w : Head) :
    learned q w ↔ (w.lo ≤ w.hi ∧ w.hi ≤ q.data.length) ∧
      w.lo ≤ answer q.key q.data ∧ answer q.key q.data ≤ w.hi := by
  change (bounds q w && (decide (w.lo ≤ answer q.key q.data) &&
    (decide (answer q.key q.data ≤ w.hi) && true))) = true ↔ _
  simp [bounds]

theorem partition (q : Input) (ok : search.allowed q)
    (i : Nat) (h : i < q.data.length) : q.data[i] < q.key ↔ i < answer q.key q.data := by
  have sorted : q.data.Pairwise (· ≤ ·) := (of_decide_eq_true ok).2
  simpa [answer] using Theseus.Framework.Buffer.Scalar.partitionAt
    (fun z => decide (q.key ≤ z)) q.data sorted (by simp; intros; omega) i h

theorem laws : Valid search learned := by
  constructor
  · intro q _
    rw [learned_iff]
    simp [search, answer, List.findIdx_le_length]
  · intro q w ok prior guard
    have lt : w.lo < w.hi := of_decide_eq_true guard
    rw [learned_iff] at prior ⊢
    have left : w.lo ≤ pivot w := by unfold pivot; omega
    have right : pivot w < w.hi := by unfold pivot; omega
    have inside : pivot w < q.data.length := by omega
    have hit : q.data[pivot w]? = some q.data[pivot w] := List.getElem?_eq_getElem inside
    have pos := partition q ok _ inside
    simp only [search, advance, hit, Option.getD_some]
    split <;> dsimp <;> omega
  · intro q w _ prior done
    rw [learned_iff] at prior
    have ge : ¬ w.lo < w.hi := of_decide_eq_false done
    exact decide_eq_true (show w.lo = answer q.key q.data by omega)

theorem result : Claim program := viaInvariant learned learned.safe laws
end App
