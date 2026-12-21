import Theseus.Framework.MutableInfer
import FlagProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Flag
cpp_mutable program "_Z10dutch_flagPii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun v => 0 ≤ v ∧ v ≤ 2))
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·))
  invariant (fun xs _ a lo mid hi _ =>
    a.Perm xs ∧ lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ a.length ∧
    Each a (fun i v => (i < lo → v = 0) ∧
      (lo ≤ i → i < mid → v = 1) ∧ (hi ≤ i → v = 2)))
  decreases (fun _ _ _ _ mid hi _ => hi - mid)
#print axioms correct
end Demo.Flag
