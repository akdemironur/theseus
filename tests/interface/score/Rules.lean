import Spec
import Theseus.Interface.Catalog

namespace App
open Theseus.Interface

def names := ["value", "positive", "compare"]
def enabled : Mask := []
def catalog : Catalog Input where
  dimensions := names.length
  cost m := (if 0 ∈ m then 2 else 0) + (if 1 ∈ m then 1 else 0) + (if 2 ∈ m then 4 else 0)
  library m x :=
    let view := (if 0 ∈ m then [x] else []) ++ (if 1 ∈ m then [if x > 0 then 1 else 0] else [])
    menu view 0 ([.emit 0,.emit 1] ++ if 2 ∈ m then [.emit (if x < 1 then 0 else 1)] else [])

end App
