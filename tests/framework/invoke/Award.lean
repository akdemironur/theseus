import Theseus.Framework.Invoke
import Theseus.Library.Tutorial.Contract
import Theseus.Library.Tutorial.Program
import Theseus.Library.Tutorial.Library

namespace InvokeCases
open Theseus.Library.Tutorial

cpp_invoke Award (library, program, "_Z5awardRi", 180, none) : Spec => 42

end InvokeCases
