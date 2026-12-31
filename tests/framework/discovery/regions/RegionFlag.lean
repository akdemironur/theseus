import Theseus.Framework.RegionDiscover
import FlagProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Infer.Flag
cpp_discover_regions Demo.Flag.program "_Z10dutch_flagPii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun v => 0 ≤ v ∧ v ≤ 2))
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·))
#print axioms correct
end Demo.Infer.Flag
