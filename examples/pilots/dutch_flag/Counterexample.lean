import Spec
import Theseus.Framework.Counterexample
import Theseus.Framework.DirectCall

namespace App
open Theseus Framework.Counterexample Framework.Buffer.Scalar.Witness

def input : List Int := [2,1]
def info : Info := ⟨.void, .prvalue, "dutch_flag"⟩
def entry : State :=
  .live [.invoke info symbol [0,1]] (arguments base input).reverse (caller input)

def zeros (vs : Stack) (out : Memory) : Bool :=
  match vs, out.blocks[base.block]? with
  | [.unit], some (some b) => b.cells.getD 0 b.fill == .num 0 && b.cells.getD 1 b.fill == .num 0
  | _, _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem trace : ∃ vs out, Reaches program .all entry (.live [] vs out) ∧ zeros vs out = true :=
  witness 256 (by decide +kernel)

-- [0,0] is sorted, but even its first element is absent from the input.
theorem ordered : ([0,0] : List Int).Pairwise (· ≤ ·) := by simp

theorem violation : ¬ Claim program := by
  intro claim
  have ready : callReady (caller input) base input [0,1] (arguments base input).reverse [] :=
    ⟨rfl, by decide, Framework.Buffer.Direct.witness input, by decide, rfl⟩
  obtain ⟨out, ys, ⟨_, perm⟩, ⟨_, b, present, _, _, _, values⟩, _, promise⟩ :=
    claim.2.2 _ _ _ info [] _ _ _ (by simp [input, allowed]) ready
  obtain ⟨vs, actual, path, observed⟩ := trace
  obtain ⟨rfl, rfl⟩ := agrees path promise
  unfold zeros at observed
  rw [present] at observed
  have first := (Bool.and_eq_true _ _).mp observed |>.1
  have len : 0 < ys.length := by rw [perm.length_eq]; decide
  have value : b.cells.getD 0 b.fill = .num ys[0] := (values _ _ (List.getElem?_eq_getElem len)).2
  rw [value] at first
  have eq : ys[0] = 0 := eq_of_beq first
  have mem := perm.mem_iff.mp (List.getElem_mem len)
  simp [input, eq] at mem

end App
