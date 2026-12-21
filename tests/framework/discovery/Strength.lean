import Theseus.Framework.Discover
import StrengthProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Strength.Affine
cpp_discover program "_Z6expandPii"
  requires (fun xs _ => xs.length ≤ 715827882)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num (3 * xs.length))
#print axioms correct
end Strength.Affine

namespace Strength.Content
cpp_discover program "_Z12shift_valuesPii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun x => -2147483648 ≤ x ∧ x < 2147483647))
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ ∀ j, j < a.length → cell a j = cell xs j + 1)
#print axioms correct
end Strength.Content

namespace Strength.TwoEnds
cpp_discover program "_Z6mirrorPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ a.Perm xs ∧
    Each a (fun j x => x = cell xs (xs.length - 1 - j)))
#print axioms correct
end Strength.TwoEnds
