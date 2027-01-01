import Witness
import Theseus.Framework.Counterexample

-- Control case for a separate import of UniqueInt::reset(int*).
-- reset(nullptr) retires the owned int and clears the field.
namespace App.Reset
open Theseus Framework.Counterexample Witness

def entry := State.live [.invoke ⟨.void, .prvalue, "call"⟩ symbol [0, 1]]
  [.ptr .null, .ptr self] (caller (some (.initialized 17)))

def disposed (vs : Stack) (out : Memory) : Bool :=
  match vs, out.blocks[3]?, out.load (.loc ptr) with
  | [.unit], some none, .ok (.ptr ⟨0, 0⟩) => true
  | _, _, _ => false

theorem trace : ∃ vs out, Reaches program .all entry (.live [] vs out) ∧
    disposed vs out = true :=
  witness 128 (by decide +kernel)

end App.Reset
