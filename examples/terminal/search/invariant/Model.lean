import Spec
import Theseus.Interface.Induction

/-! The induction problem for search.cpp's count_equal. The only link to
the imported program below is conditional on the three loop obligations. -/
namespace App
open Theseus Framework Framework.Buffer.Scalar Logic Induction

structure Input where
  data : List Int
  key : Int
  deriving Inhabited, DecidableEq, Hashable

instance : Lean.ToJson Input where
  toJson q := Lean.Json.mkObj [("data", Lean.toJson q.data), ("key", Lean.toJson q.key),
    ("expected", Lean.toJson (objective q.data q.key))]

structure Head where
  i : Nat
  count : Nat
  deriving Inhabited, DecidableEq, Hashable, Lean.ToJson

abbrev Inv := Candidate Input Head

instance (xs : List Int) (key : Int) : Decidable (allowed xs key) := by
  unfold allowed
  infer_instance

def advance (q : Input) (w : Head) : Head :=
  ⟨w.i + 1, w.count + if q.data[w.i]? = some q.key then 1 else 0⟩

def scan : Problem Input Head where
  allowed q := decide (allowed q.data q.key)
  start _ := ⟨0,0⟩
  guard q w := decide (w.i < q.data.length)
  next := advance
  post q w := decide (w.count = objective q.data q.key)

def bounds : Inv := fun q w => decide (w.count ≤ w.i ∧ w.i ≤ q.data.length)

def annotation (q : Input) (inv : Inv) : Loop Head where
  valid w := inv q w
  slots _ := 5
  locals w := [w.count, w.i, q.key, q.data.length]
  rank w := q.data.length - w.i

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Check the actual initialization, guard, reads, updates and return once.
No claim of correctness is available until a candidate supplies the laws. -/
theorem viaInvariant (inv : Inv) (safe : ∀ q w, inv q w → bounds q w)
    (laws : Valid scan inv) : Claim program := by
  cpp_scalar_enter selected
  intro c key domain room
  have h : scan.allowed ⟨c.xs,key⟩ := decide_eq_true domain
  unfold allowed at domain
  have bound : objective c.xs key ≤ c.xs.length := List.count_le_length
  have arity : (layout c.base c.xs.length key).length = 3 := rfl
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (annotation ⟨c.xs,key⟩ inv) ⟨0,0⟩
  all_goals simp only [annotation]
  · exact laws.entry _ h
  · intro w valid
    cpp_scalar_run
  · intro w valid progress
    have lt : w.i < c.xs.length := by omega
    have small : w.count ≤ w.i := (of_decide_eq_true (safe _ _ valid)).1
    have hit : c.xs[w.i]? = some c.xs[w.i] := List.getElem?_eq_getElem lt
    have keep := laws.step _ w h valid (decide_eq_true lt)
    cpp_scalar_run
    cpp_scalar_if (c.xs[w.i] = key)
    case positive | negative =>
      refine ⟨advance ⟨c.xs,key⟩ w, keep, by simp only [advance]; omega, ?_, rfl⟩
      simp only [advance, hit, Option.some.injEq]
      split <;> first | contradiction | rfl
  · intro w valid done
    have ge : ¬ w.i < c.xs.length := by omega
    have answer : w.count = objective c.xs key := of_decide_eq_true
      (laws.exit _ w h valid (decide_eq_false ge))
    cpp_scalar_run

end App
