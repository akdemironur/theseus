import tests.framework.lowering.EntryReflect
import tests.framework.lowering.Profile

/-! The reverse direction preserves exact finite costs. Termination here
uses a distinct, checked bound for every prefix from the concrete source.
Finite simulation alone would leave divergence open. -/
namespace Theseus.Framework.Lower.Entry

structure Complete {f : Fn} (p : Program) (site : String) (arg : Actual f) (m : Memory)
    (out : Outcome) (i j : Nat) : Prop where
  source : Acc (fun t s => Move s t) (first site arg m)
  target : Acc (fun t s => Step p .all s t) (call site arg m)
  paths : ∀ n t, Steps p .all n (call site arg m) t ↔
    ∃ q, FromCall site arg m n q ∧ image site arg m q = t
  events : ∀ {n t}, Steps p .all n (call site arg m) t → Ledger.Walk p .all (call site arg m) [] t
  results : ∀ n v, Steps p .all n (call site arg m) (.final v) ↔ v = out ∧ (n = i ∨ n = j)

private theorem sourceAcc {s : Config} (limit : Nat)
    (bound : ∀ {n t}, Prefix n s t → n ≤ limit) : Acc (fun t s => Move s t) s := by
  induction limit generalizing s with
  | zero =>
    exact Acc.intro s fun _ h => False.elim (Nat.not_succ_le_zero 0 (bound (.cons h .refl)))
  | succ n ih =>
    exact Acc.intro s fun _ h => ih fun trail => Nat.le_of_succ_le_succ (bound (.cons h trail))

private theorem targetAcc {p : Program} {s : State} (limit : Nat)
    (bound : ∀ {n t}, Steps p .all n s t → n ≤ limit) :
    Acc (fun t s => Step p .all s t) s := by
  induction limit generalizing s with
  | zero =>
    exact Acc.intro s fun _ h => False.elim (Nat.not_succ_le_zero 0 (bound (.cons h .refl)))
  | succ n ih =>
    exact Acc.intro s fun _ h => ih fun trail => Nat.le_of_succ_le_succ (bound (.cons h trail))

theorem complete {p : Program} {f : Fn} {site : String} {m : Memory} {arg : Actual f}
    {out : Outcome} {a b : Nat} (d : Dispatch p f)
    (runtime : m.inConstant = false) (flat : Flat m)
    (proof : Profile (first site arg m) out a b) : Complete p site arg m out (a+1) (b+1) := by
  refine ⟨sourceAcc _ proof.bound,targetAcc (max a b + 1) ?_,
    fun _ _ => steps_iff d runtime flat proof.orders,
    fun path => silent_endpoint d runtime flat proof.orders path,?_⟩
  · intro n t path
    obtain ⟨q,body,_⟩ := reflect d runtime flat proof.orders path
    cases body with
    | zero => exact Nat.zero_le _
    | bound trace => exact Nat.succ_le_succ (proof.bound trace)
  · intro n v
    rw [final_iff d runtime flat proof.orders]
    constructor
    · intro path
      cases path with
      | bound trace =>
        obtain ⟨eq,cost⟩ := proof.finals.mp trace
        exact ⟨eq,by omega⟩
    · rintro ⟨rfl,cost⟩
      cases n with
      | zero => omega
      | succ n => exact .bound (proof.finals.mpr ⟨rfl,by omega⟩)

#print axioms complete
end Theseus.Framework.Lower.Entry
