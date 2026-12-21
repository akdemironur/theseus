import tests.framework.lowering.Reflect
import tests.framework.lowering.EntryProof

namespace Theseus.Framework.Lower.Entry

variable {p : Program} {f : Fn} {site : String} {m : Memory} {a : Actual f}
  {n : Nat} {u : State} {out : Outcome}

/-- Count invocation itself. Reflection for the remaining prefix needs the
comparison restriction on all reachable source configurations after binding. -/
theorem reflect (d : Dispatch p f) (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site a m)) (path : Steps p .all n (call site a m) u) :
    ∃ s, FromCall site a m n s ∧ image site a m s = u := by
  cases path with
  | refl => exact ⟨.pending,.zero,rfl⟩
  | cons step tail =>
    have one : fixedSuccessors p (call site a m) := rfl
    have same := one.unique step (dispatch d runtime site a)
    rw [same] at tail
    obtain ⟨t,body,eq⟩ := Prefix.reflect tail (clean site a flat) safe
    exact ⟨.afterBind t,.bound body,eq⟩

/-- Equality of the finite state sets at each exact step count, expressed
pointwise. There is no injectivity assumption on the live code image. -/
theorem steps_iff (d : Dispatch p f) (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site a m)) :
    Steps p .all n (call site a m) u ↔ ∃ s, FromCall site a m n s ∧ image site a m s = u := by
  refine ⟨reflect d runtime flat safe, ?_⟩
  rintro ⟨s,path,rfl⟩
  exact (simulate d runtime flat path).1

/-- Every reflected endpoint admits the empty-ledger walk from the same invocation. -/
theorem silent_endpoint (d : Dispatch p f) (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site a m)) (path : Steps p .all n (call site a m) u) :
    Ledger.Walk p .all (call site a m) [] u := by
  obtain ⟨s,src,rfl⟩ := reflect d runtime flat safe path
  exact (simulate d runtime flat src).2

/-- Final states preserve the outcome itself, including binding failures. -/
theorem final_iff (d : Dispatch p f) (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site a m)) :
    Steps p .all n (call site a m) (.final out) ↔
    FromCall site a m n (.afterBind (.final out)) := by
  constructor
  · intro path
    obtain ⟨s,src,eq⟩ := reflect d runtime flat safe path
    cases s with
    | pending => cases eq
    | afterBind t =>
      cases t with
      | live => cases eq
      | final v =>
        change State.final v = State.final out at eq
        cases eq
        exact src
  · intro path
    exact (simulate d runtime flat path).1

private theorem counted {s t : State} (path : Reaches p .all s t) : ∃ k, Steps p .all k s t := by
  induction path with
  | refl => exact ⟨0,.refl⟩
  | cons step _ ih =>
    obtain ⟨k,tail⟩ := ih
    exact ⟨k+1,.cons step tail⟩

/-- Equality of all finite outcomes, without fixing the number of steps. -/
theorem outcomes_iff (d : Dispatch p f) (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site a m)) :
    Reaches p .all (call site a m) (.final out) ↔
    ∃ k, FromCall site a m k (.afterBind (.final out)) := by
  constructor
  · intro path
    obtain ⟨k,steps⟩ := counted path
    exact ⟨k,(final_iff d runtime flat safe).mp steps⟩
  · rintro ⟨_,path⟩
    exact (simulate d runtime flat path).2.reaches

#print axioms reflect
#print axioms steps_iff
#print axioms silent_endpoint
#print axioms final_iff
#print axioms outcomes_iff

end Theseus.Framework.Lower.Entry
