import Theseus.Library.Mini.PlanOwnership
import Theseus.Library.Mini.TrackedOwnership

open Theseus Theseus.Logic Theseus.Library.Mini

example : Budget.initial.Legal := Budget.initial_legal

example (n : Nat) : ∃ out, Budget.Successes .copy ⟨-1,n,0⟩ n out ∧ out.copies = 0 :=
  Budget.until_failure (c := .copy) rfl

example (n : Nat) (out : Budget) :
    ¬ Budget.Successes .allocation ⟨n,-1,0⟩ (n+1) out := by
  intro run
  obtain ⟨eq,ge⟩ := Budget.no_extra run (by simp [Budget.left])
  simp only [Budget.left] at eq
  change 0 ≤ out.allocations at ge
  omega

example : (Budget.mk 1 0 2147483647).record = ⟨1,0,2147483647⟩ := rfl
example (n : Nat) : Budget.Successes .allocation Budget.initial n Budget.initial :=
  Budget.disabled_success (by decide) n

example (m : Memory) (q : Plan) (x : Item) (dead : m.blocks[x.root]? = some none) :
    ¬ ItemAt m q x := by
  intro h
  cases dead.symm.trans h.layout.direct.present
