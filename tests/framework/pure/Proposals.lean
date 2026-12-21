import Theseus.Framework.PureHints
import tests.framework.pure.Replay

/-! The producer must reproduce the seven literal proofs exactly. Neither
Replay nor Certified imports any producer declarations. -/
namespace Theseus.Tests.PureSites.Trace
open Framework.Pure

theorem findSum : Hints.linear queueFacts signedSum = some signedProof := by decide
theorem findTurn : Hints.linear queueFacts singleTurn true = some turnProof := by decide
theorem findLower : Hints.linear offsetFacts stepMin = some minProof := by decide
theorem findUpper : Hints.linear offsetFacts stepMax = some maxProof := by decide
theorem findIncrement : Hints.modular .w32 [] (incrementLeft,plusOne) = some regular := by decide
theorem findWrap : Hints.modular .w32 atMax (incrementLeft,.lit (-2147483648)) (some 0) = some wrap :=
  by decide
theorem findDifference : Hints.modular .w32 [] offsetEdge = some subtract := by decide

-- The producer leaves these local claims open.
theorem unknownStronger : Hints.linear queueFacts ⟨-1,-1,0,2147483646⟩ = none := by decide
theorem unknownWidth : Hints.modular .w64 [] (incrementLeft,plusOne) = none := by decide
theorem unknownPremise : Hints.modular .w32 [] (incrementLeft,.lit (-2147483648)) (some 0) = none :=
  by decide

end Theseus.Tests.PureSites.Trace
