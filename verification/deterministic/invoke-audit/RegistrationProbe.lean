import tests.framework.invoke.Award
import Theseus.Framework.Automatic.Mode

/-! An active tag whose immediate proof depends on a private, opaque
alias of an actual accepted result. A second tag is independent. -/
namespace RegistrationProbe
open Theseus.Logic Theseus.Library.Tutorial

private opaque concealed : NormalResult program 42 := InvokeCases.Award.safe

@[cpp_operation] theorem forwarded : NormalResult program 42 := concealed
@[cpp_operation] theorem unrelated : True := True.intro

end RegistrationProbe
