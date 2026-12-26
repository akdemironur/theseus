import Spec
import Theseus.Framework.ScalarLaws
import Theseus.Interface.Induction

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic Induction

structure Input where
  data : List Int
  key : Int
  deriving Inhabited, DecidableEq, Hashable, Lean.ToJson

structure Head where
  lo : Nat
  hi : Nat
  mid : Nat
  deriving Inhabited, DecidableEq, Hashable, Lean.ToJson

abbrev Inv := Candidate Input Head

instance (xs : List Int) (key : Int) : Decidable (allowed xs key) := by
  unfold allowed
  infer_instance

def pivot (s : Head) := s.lo + (s.hi - s.lo) / 2
def advance (q : Input) (s : Head) : Head :=
  let m := pivot s
  if q.data[m]?.getD 0 < q.key then ⟨m+1,s.hi,m⟩ else ⟨s.lo,m,m⟩

def search : Problem Input Head where
  allowed q := decide (allowed q.data q.key)
  start q := ⟨0,q.data.length,0⟩
  guard _ s := decide (s.lo < s.hi)
  next := advance
  post q s := decide (s.lo = answer q.key q.data)

def bounds : Inv := fun q s => decide (s.lo ≤ s.hi ∧ s.hi ≤ q.data.length)

def annotation (q : Input) (inv : Inv) : Loop Head where
  valid s := inv q s
  slots _ := 6
  locals s := [s.mid,s.hi,s.lo,q.key,q.data.length]
  rank s := s.hi - s.lo

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem viaInvariant (inv : Inv) (safe : ∀ q w, inv q w → bounds q w)
    (laws : Valid search inv) : Claim program := by
  cpp_scalar_enter selected
  intro c key domain room
  have h : search.allowed ⟨c.xs,key⟩ := decide_eq_true domain
  obtain ⟨fits,sorted⟩ := domain
  have bound : answer key c.xs ≤ c.xs.length := List.findIdx_le_length
  have arity : (layout c.base c.xs.length key).length = 3 := rfl
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (annotation ⟨c.xs,key⟩ inv) ⟨0,c.xs.length,0⟩
  all_goals simp only [annotation]
  · exact laws.entry _ h
  · intro w valid
    cpp_scalar_run
  · intro w valid progress
    have window : w.lo ≤ w.hi ∧ w.hi ≤ c.xs.length := of_decide_eq_true (safe _ _ valid)
    have lt : w.lo < w.hi := by omega
    have left : w.lo ≤ pivot w := by unfold pivot; omega
    have right : pivot w < w.hi := by unfold pivot; omega
    have inside : pivot w < c.xs.length := by omega
    have hit : c.xs[pivot w]? = some c.xs[pivot w] := List.getElem?_eq_getElem inside
    have keep := laws.step _ w h valid (decide_eq_true lt)
    repeat' first | apply halfDiff | cpp_scalar_step
    cpp_scalar_if (c.xs[pivot w] < key)
    case positive | negative =>
      refine ⟨advance ⟨c.xs,key⟩ w, keep, ?_, ?_, rfl⟩
      all_goals simp only [advance, hit, Option.getD_some]
      all_goals split <;> first | contradiction | rfl | (dsimp; omega)
  · intro w valid done
    have ge : ¬ w.lo < w.hi := by omega
    have result : w.lo = answer key c.xs :=
      of_decide_eq_true (laws.exit _ w h valid (decide_eq_false ge))
    cpp_scalar_run

end App
