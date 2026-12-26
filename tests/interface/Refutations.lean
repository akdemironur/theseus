import Theseus.Framework.Inspect
import Theseus.Interface.Induction

namespace NegationTest
open Lean Elab Tactic Theseus.Framework.VC.Inspect Theseus.Induction

elab "check_refutations " names:str* : tactic => do
  let [n] ← capture | throwError "expected one goal"
  let row ← describe n
  let found ← ofExcept <| row.getObjVal? "refutations"
  let want := toJson (names.map (·.getString))
  unless found == want do throwError "expected {want}, found {found}"

@[theseus_refutation] theorem irreflexive (n : Nat) : ¬ n < n := Nat.lt_irrefl _
@[theseus_refutation] theorem conditional (n : Nat) (absurd : False) : ¬ n = n := absurd.elim

example (n : Nat) (h : n < n) : n < n := by
  check_refutations "NegationTest.irreflexive"
  exact h

example (n : Nat) : n = n := by
  check_refutations
  rfl

def task : Problem Bool Nat := ⟨id, fun _ => 0, fun _ _ => false, fun _ s => s, fun _ _ => false⟩
def samples := [(true,0)]
def weak : Candidate Bool Nat := fun _ _ => true
cpp_check_invariant bad for task with weak on samples

example (h : Valid task weak) : Valid task weak := by
  check_refutations "NegationTest.bad"
  exact h

end NegationTest
