import Theseus.Framework.SeparationHints
import tests.framework.plan.ExtractionScale
import tests.framework.plan.ExtractionControls

namespace Theseus.Tests.Extraction.Proposals
open Framework.Separation Hints

theorem first : plan takeOne = .ok single := rfl
theorem second : plan takeBoth = .ok double := rfl
theorem third : plan swapRest = .ok swap := rfl
theorem short : plan takeBoth 1 = .error (.exhausted left) := rfl
theorem consumed : plan reused = .error (.absent right) := rfl
theorem missing : plan lost = .error .mismatch := rfl
theorem repeated : plan duplicate = .error .mismatch := rfl
theorem small : plan (Scale.job 4) = .ok (Scale.reversal 4) := rfl
theorem larger : plan (Scale.job 16) = .ok (Scale.reversal 16) := rfl

#eval IO.println (String.intercalate "\n" (inspect double))

end Theseus.Tests.Extraction.Proposals
