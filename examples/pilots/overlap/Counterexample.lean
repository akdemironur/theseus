import Spec
import Theseus.Framework.Counterexample
import Theseus.Framework.DirectCall

namespace App
open Theseus Framework.Counterexample Framework.Buffer.Scalar.Witness

-- With 'if (0 < n)', every nonempty range moves forward. The first store
-- overwrites 7 before the second load. The last cell becomes 4 instead of 7.
def input : List Int := [4,7,9]
def info : Info := ⟨.void, .prvalue, "move_range"⟩
def call : State :=
  .live [.invoke info symbol [0,1,2,3]] (arguments base 0 1 2).reverse (caller input)

def wrong (_ : Stack) (out : Memory) : Bool :=
  match out.blocks[base.block]? with
  | some (some b) => b.cells.getD 2 b.fill == .num 4
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem violation : ¬ Claim program := by
  intro claim
  obtain ⟨stack, actual, path, observed⟩ :=
    witness (p := program) (s := call) (inspect := wrong) 256 (by decide +kernel)
  have ready : callReady (caller input) base input 0 1 2 [0,1,2,3]
      (arguments base 0 1 2).reverse [] := by
    exact ⟨rfl, by decide, Framework.Buffer.Direct.witness input, by decide, rfl⟩
  obtain ⟨out, ys, copied, ⟨_, b, present, _, _, _, values⟩, _, promise⟩ :=
    claim.2.2 _ _ _ _ _ _ info [] _ _ _ (by unfold allowed; decide) ready
  obtain ⟨_, rfl⟩ := agrees path promise
  have last : ys[2]? = some 7 := copied.2 2 (by decide)
  have expected : b.cells.getD 2 b.fill = .num 7 := (values 2 7 last).2
  unfold wrong at observed
  rw [present] at observed
  change (b.cells.getD 2 b.fill == .num 4) = true at observed
  rw [expected] at observed
  contradiction

end App
