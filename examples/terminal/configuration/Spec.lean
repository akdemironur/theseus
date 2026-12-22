import Imported
import Theseus.Framework.UnaryCall

namespace App
open Theseus Theseus.Framework

def Claim (p : Program) : Prop :=
  Unary.Contract p symbol (fun _ => True) (fun _ => .num 7) 1

end App
