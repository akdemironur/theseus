import Spec
import Theseus.Framework.Counterexample
import Theseus.Framework.ScalarWitness

namespace App
open Theseus Framework.Counterexample Framework.Buffer.Scalar.Witness

-- Mutant: a[n] = 0 before the loop. Reverse [7,4] starting one cell into
-- [71,7,4,83]. The requested result is correct but 83 is overwritten.
def before := caller [71,7,4,83]
def offset : Addr := ⟨1,1⟩
def info : Info := ⟨.void,.prvalue,"reverse"⟩
def entry : State := .live [.invoke info symbol [0,1]]
  (arguments offset [7,4]).reverse before

theorem ready : callReady before offset [7,4] [0,1] (arguments offset [7,4]).reverse [] := by
  refine ⟨rfl,⟨by decide,_,rfl,rfl,rfl,by decide,?_⟩,by decide,rfl⟩
  rintro (_|_|_) x h <;> first | contradiction | cases h; exact ⟨rfl,rfl⟩

def observed (stack : Stack) (out : Memory) : Bool :=
  match stack, out.blocks[offset.block]? with
  | [.unit], some (some b) =>
    b.cells[0]? == some (Value.num 71) && b.cells[1]? == some (Value.num 4) &&
    b.cells[2]? == some (Value.num 7) && b.cells[3]? == some (Value.num 0)
  | _,_ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem trace : ∃ vs out, Reaches program .all entry (.live [] vs out) ∧ observed vs out = true :=
  witness 256 (by decide +kernel)

theorem violation : ¬ Claim program := by
  intro claim
  obtain ⟨out,⟨_,_,kept⟩,promise⟩ := claim.2.2 _ _ _ info [] _ _ _
    (by unfold allowed; decide) ready
  obtain ⟨_,_,path,bad⟩ := trace
  obtain ⟨rfl,rfl⟩ := agrees path promise
  obtain ⟨cells,present,away⟩ := kept.2.2.2.2 (block [71,7,4,83]) rfl
  have right : cells[3]? = some (.num 83) := (away 3 (Or.inr (by decide))).trans rfl
  simp [observed,present,right] at bad
  exact absurd bad.2 (by decide)

end App
