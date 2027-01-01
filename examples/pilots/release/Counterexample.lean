import Witness
import Theseus.Framework.Counterexample

namespace App
open Theseus Framework.Counterexample Witness

def entry := State.live [.invoke ⟨.ptr .int, .prvalue, "call"⟩ symbol [0]]
  [.ptr self] (caller (some (.initialized 17)))

-- The mutant still returns the entry pointer but its allocation is gone.
def dangling (vs : Stack) (out : Memory) : Bool :=
  match vs, out.blocks[3]? with
  | [.ptr ⟨3, 0⟩], some none => true
  | _, _ => false

theorem trace :
    ∃ vs out, Reaches program .all entry (.live [] vs out) ∧ dangling vs out = true :=
  witness 128 (by decide +kernel)

theorem violation : ¬ Claim program := by
  intro claim
  obtain ⟨v, out, ⟨rfl, live, _⟩, run⟩ := claim.2.2 _ _ _ _ (valid (some (.initialized 17)))
    ⟨.ptr .int, .prvalue, "call"⟩ [] [0] [.ptr self] [] rfl rfl
  obtain ⟨vs, actual, path, bad⟩ := trace
  obtain ⟨rfl, rfl⟩ := agrees path run
  obtain ⟨b, _, hb, _⟩ := live
  simp [dangling, oldPointer, holding, hb] at bad

end App
