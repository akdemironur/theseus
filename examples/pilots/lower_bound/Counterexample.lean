import Spec
import Theseus.Framework.Counterexample
import Theseus.Framework.ScalarWitness

namespace App
open Theseus Framework.Counterexample Framework.Buffer.Scalar.Witness

def input : List Int := [2,7,7]
def site : Info := ⟨.int, .prvalue, "duplicate key"⟩
def entry := State.live [.invoke site symbol [0,1,2]]
  (arguments base input 7).reverse (caller input)

def returnedThree : Stack → Memory → Bool
  | [.num n], _ => n == 3
  | _, _ => false

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem trace : ∃ vs out, Reaches program .all entry (.live [] vs out) ∧
    returnedThree vs out = true := by
  apply witness 512
  decide +kernel

theorem violation : ¬ Claim program := by
  intro promised
  have valid : allowed input 7 := by unfold allowed; decide
  have ready : callReady (caller input) base input 7 [0,1,2]
      (arguments base input 7).reverse [] :=
    ⟨rfl, by decide, live _, by decide, rfl⟩
  obtain ⟨_, _, _, _, _, run⟩ := promised.2.2 _ _ _ _ site [] _ _ _ valid ready
  obtain ⟨_, _, path, seen⟩ := trace
  rw [(agrees path run).1] at seen
  exact Bool.false_ne_true seen

end App
