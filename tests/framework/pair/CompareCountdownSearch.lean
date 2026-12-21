import CompareCountdownRule

/-! Search finite affine encodings without importing any provider.
    Every successful comparison covers all eleven public inputs,
    including refusal, and every reply permitted by the private rule. -/
namespace Accumulator.Comparison
open Theseus

inductive Coding where
  | up (base : Int)
  | down (base : Int)
  deriving DecidableEq

def Coding.apply : Coding → Int → Int
  | .up b, n => b + n
  | .down b, n => b - n

def candidates : List Coding :=
  (List.range 11).flatMap fun (b : Nat) => [.up b,.down b]

def row (d : Model) (f : Int → Int) (n : Int) : Bool :=
  let r := f n
  d.allows r && decide (d.debit r = f (next n)) &&
    decide (d.replies r ≠ []) && (d.replies r).all (fun z => decide (z = answer n)) &&
    decide (d.reads r = n) && decide (d.writes r = true → n ≠ 10)

def test (d : Model) (f : Int → Int) : Bool :=
  decide (d.slots = 1) && (List.range 11).all (fun n => row d f n)

def search (d : Model) : Option Coding := candidates.find? (fun c => test d c.apply)

theorem sound {d : Model} {f : Int → Int} (ok : test d f = true) : Laws d f := by
  obtain ⟨cost,ok⟩ := Bool.and_eq_true_iff.mp ok
  have covers : ∀ n, Bound n →
      ((((d.allows (f n) = true ∧ d.debit (f n) = f (next n)) ∧ d.replies (f n) ≠ []) ∧
        (∀ z ∈ d.replies (f n), z = answer n)) ∧ d.reads (f n) = n) ∧
        (d.writes (f n) = true → n ≠ 10) := by
    intro n bound
    unfold Bound at bound
    have h := List.all_eq_true.mp ok n.toNat (List.mem_range.mpr (by omega))
    have atN : row d f n = true := by
      rw [Int.toNat_of_nonneg bound.1] at h
      exact h
    simpa only [row,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using atN
  exact ⟨of_decide_eq_true cost,fun n h => (covers n h).1.1.1.1.1,
    fun n h => (covers n h).1.1.1.1.2,fun n h => (covers n h).1.1.1.2,
    fun n h => (covers n h).1.1.2,fun n h => (covers n h).1.2,fun n h => (covers n h).2⟩

theorem found {d : Model} {c : Coding} (hit : search d = some c) : Laws d c.apply := by
  have passed := List.find?_some hit
  exact sound passed

theorem derive {S : Type} {p : Program} {a g : String} {V : View S} {d : Model}
    (proof : Methods p a g V d) (hit : (search d).isSome) :
    Spec p a g (encode V ((search d).get hit).apply) :=
  install proof (found (Option.some_get hit).symm)

#print axioms sound
#print axioms found
#print axioms derive
end Accumulator.Comparison
