import Spec
import Theseus.Interface.Induction

/-! The induction problem for search.cpp's count_from_ends. The only link to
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
  lo : Nat
  hi : Nat
  count : Nat
  deriving Inhabited, DecidableEq, Hashable, Lean.ToJson

abbrev Inv := Candidate Input Head
abbrev Policy := Input → Head → Bool

instance (xs : List Int) (key : Int) : Decidable (allowed xs key) := by
  unfold allowed
  infer_instance

def hit (q : Input) (i : Nat) := if q.data[i]? = some q.key then 1 else 0

def advance (left : Policy) (q : Input) (w : Head) : Head :=
  if left q w then ⟨w.lo+1,w.hi,w.count + hit q w.lo⟩
  else ⟨w.lo,w.hi-1,w.count + hit q (w.hi-1)⟩

def sweep (left : Policy) : Problem Input Head where
  allowed q := decide (allowed q.data q.key)
  start q := ⟨0,q.data.length,0⟩
  guard _ w := decide (w.lo < w.hi)
  next := advance left
  post q w := decide (w.count = objective q.data q.key)

def preferHit : Policy := fun q w => decide (q.data[w.lo]? = some q.key)
def scan := sweep preferHit

def bounds : Inv := fun q w =>
  decide (w.lo ≤ w.hi ∧ w.hi ≤ q.data.length ∧ w.count + (w.hi-w.lo) ≤ q.data.length)

def annotation (q : Input) (inv : Inv) : Loop Head where
  valid w := inv q w
  slots _ := 6
  locals w := [w.count, w.hi, w.lo, q.key, q.data.length]
  rank w := w.hi - w.lo

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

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
  cpp_scalar_loop (annotation ⟨c.xs,key⟩ inv) ⟨0,c.xs.length,0⟩
  all_goals simp only [annotation]
  · exact laws.entry _ h
  · intro w valid
    cpp_scalar_run
  · intro w valid progress
    have window : w.lo ≤ w.hi ∧ w.hi ≤ c.xs.length ∧ w.count + (w.hi-w.lo) ≤ c.xs.length :=
      of_decide_eq_true (safe _ _ valid)
    have lt : w.lo < w.hi := by omega
    have front : w.lo < c.xs.length := by omega
    have back : w.hi-1 < c.xs.length := by omega
    have a : c.xs[w.lo]? = some c.xs[w.lo] := List.getElem?_eq_getElem front
    have b : c.xs[w.hi-1]? = some c.xs[w.hi-1] := List.getElem?_eq_getElem back
    have keep := laws.step _ w h valid (decide_eq_true lt)
    cpp_scalar_run
    cpp_scalar_if (c.xs[w.lo] = key)
    case' negative => cpp_scalar_if (c.xs[w.hi-1] = key)
    all_goals
      refine ⟨advance preferHit ⟨c.xs,key⟩ w, keep, ?_, ?_, rfl⟩
      all_goals simp only [advance, preferHit, hit, a, b, Option.some.injEq, decide_eq_true_eq]
      all_goals repeat' first | split | contradiction | rfl | (dsimp; omega)
      all_goals rw [show (↑w.hi : Int) - 1 = ↑(w.hi-1) by omega]; rfl
  · intro w valid done
    have ge : ¬ w.lo < w.hi := by omega
    have answer : w.count = objective c.xs key := of_decide_eq_true
      (laws.exit _ w h valid (decide_eq_false ge))
    cpp_scalar_run

end App
