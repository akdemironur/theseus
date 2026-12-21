import DebitSource
import Theseus.Framework.Client

namespace Debit
open Theseus Logic Framework.SpecCheck

theorem specification (n : Int) (input : Fits n) :
    cpp_ref program "debit" [n ↦ if n < 4 then 0 else n-4] returns
      (if n < 4 then 0 else n-4) := by
  cpp_verify

theorem effect (n : Int) (input : Fits n) :
    cpp_ref program "debit" [n ↦ target n] returns (target n) := by
  have e : target n = if n < 4 then 0 else n-4 := by
    unfold target
    split <;> omega
  rw [e]
  exact specification n input

theorem client (callee : ∀ n : Int, Fits n →
    cpp_ref program "debit" [n ↦ target n] returns (target n)) :
    VerifiedMain program (· = 1) (fun _ => False) := by
  cpp_client

theorem main : VerifiedMain program (· = 1) (fun _ => False) := client effect

/-- For this executable, every actual normal result is one. This proof
    uses the independent all-choices argument and no execution witness. -/
theorem fixed : Correct source exactly := by
  intro n y _ path
  have bound : input = some n := path.1
  have eq := Option.some.inj (bound.symm.trans selected)
  have one : y = 1 := Outcome.normal.inj (main.only path.outcome)
  subst n y
  rfl

end Debit
