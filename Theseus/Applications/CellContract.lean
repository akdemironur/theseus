import Theseus.Framework.Operation

namespace Theseus.Applications.Protected
open Logic

def effect (x : Int) := if x < 2147483647 then x+1 else x

theorem signed (x : Int) (ok : Fits x) : Fits (effect x) := by
  unfold effect
  cpp_range

end Theseus.Applications.Protected
