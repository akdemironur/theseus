import Theseus.Framework
import Theseus.Logic.Programs

namespace Theseus.Applications
open Logic Framework

theorem prefixIncrement (n : Int) (input : Fits n) (room : n < 2147483647) :
    Write bumpManyPrefix "bump" n (n + 1) (n + 1) := by
  cpp_verify

end Theseus.Applications
