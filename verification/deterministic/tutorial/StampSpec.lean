import Theseus.Framework.RangeClientMode

namespace Stamp
open Theseus Framework

def result (xs : List Int) := List.replicate xs.length (6 : Int)

theorem meaning (xs : List Int) : result xs = xs.map (fun _ => 6) :=
  List.map_const'.symm

structure API (p : Program) : Prop where
  stamp : Buffer.Contract p "_Z5stampPii" (fun xs => xs.length ≤ 2147483647)
    (fun _ => 2) result

instance registered {p : Program} : Buffer.Caller.Interface (API p) p "_Z5stampPii"
    (fun xs => xs.length ≤ 2147483647) (fun _ => 2) result := ⟨API.stamp⟩

end Stamp
