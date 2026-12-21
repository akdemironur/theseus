import DebitSource
import Theseus.Framework.Client

/-! Changing the cutoff from 4 to 5 changes the branch at four.
    The checked observations are the stored credit and returned amount. -/
namespace Debit
open Theseus Logic Framework.SpecCheck

def candidate (n : Int) := if n < 5 then 0 else n - 4
def outputs (n y : Int) := y = candidate n

theorem specification (n : Int) (input : Fits n) :
    cpp_ref program "debit" [n ↦ if n < 5 then 0 else n-4] returns
      (if n < 5 then 0 else n-4) := by
  cpp_verify

cpp_check_spec sameObservations on source against exactly checks (.equivalent outputs) := by
  intro n _ y
  change y = max 0 (n - 4) ↔ y = (if n < 5 then 0 else n-4)
  split <;> omega

theorem effect (n : Int) (legal : exactly.Legal n) :
    cpp_ref program "debit" [n ↦ target n] returns (target n) := by
  have eq : target n = candidate n := (sameObservations n legal (target n)).mp rfl
  rw [eq]
  exact specification n legal.2.1.1

theorem client (callee : ∀ n : Int, exactly.Legal n →
    cpp_ref program "debit" [n ↦ target n] returns (target n)) :
    VerifiedMain program (· = 1) (fun _ => False) := by
  cpp_main
  cpp_client_run
  exact five

theorem main : VerifiedMain program (· = 1) (fun _ => False) := client effect

end Debit
