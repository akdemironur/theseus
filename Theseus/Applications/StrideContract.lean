import Theseus.Framework.Operation

namespace Theseus.Applications.Stride

def effect (x : Int) := if x ≤ 2147483645 then x+2 else x

end Theseus.Applications.Stride
