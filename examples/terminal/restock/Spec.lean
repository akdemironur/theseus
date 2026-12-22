import Imported
import Theseus.Framework.Inspect
import Theseus.Framework.VCMode

namespace App
open Theseus Framework

def allowed (xs : List Int) := xs.length ≤ 2147483647

def Claim (p : Program) : Prop :=
  Buffer.Contract p symbol allowed (fun _ => 2) (fun xs => List.replicate xs.length 4)

theorem nonempty : allowed [7] := by unfold allowed; decide

end App
