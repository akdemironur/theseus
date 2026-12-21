import Theseus.Framework.AssemblyScope
import A
import B
import AB
import BA

namespace Pair.ScopeTest
open Theseus.Framework.Assembly
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem checkA : eligible Pair.a = true := by decide +kernel
theorem checkB : eligible Pair.b = true := by decide +kernel
theorem checkAB : eligible Pair.ab = true := by decide +kernel
theorem checkBA : eligible Pair.ba = true := by decide +kernel

/-- In particular, neither constructor doubles the count of its field,
    and the temporary in the null replacement arm is included. -/
theorem inventory :
    (ids Pair.a).length = 32 ∧ (ids Pair.a).take 6 = ["d1","d2","d4","d0","d3","d5"] ∧
    ids Pair.b = ["d1","d0","d2","d3","d4"] ∧
    (ids Pair.ab).length = 37 ∧ (ids Pair.ab).take 4 = ["d1","d2","d4","d33"] ∧
    (ids Pair.ab).drop 33 = ["d32","d34","d35","d36"] ∧
    (ids Pair.ba).length = 37 ∧ (ids Pair.ba).take 4 = ["d1","d6","d7","d9"] ∧
    ((ids Pair.ba).drop 4).take 4 = ["d0","d2","d3","d4"] := by decide +kernel

#print axioms checkA
#print axioms checkB
#print axioms checkAB
#print axioms checkBA
#print axioms inventory
end Pair.ScopeTest
