import Theseus.Library.Execution

/-! Bounded positive evidence is compiled outside the universal proof. -/
namespace Theseus.Framework.Finite

macro "cpp_finite_witness " fuel:num : tactic =>
  `(tactic| exact Library.Execution.witness $fuel (by decide +kernel))

end Theseus.Framework.Finite
