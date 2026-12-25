import Spec
import Theseus.Interface.Catalog

namespace App
open Theseus.Interface

def names := ["E0", "ED", "raw lead", "range table"]
def enabled : Mask := []

-- The choice is made before seeing the second byte. The selected interval
-- rule consumes it. Only the optional table rule consumes the lead too.
def view (m : Mask) (a : Int) : List Int :=
  (if 0 ∈ m then [if a = 0xe0 then 1 else 0] else []) ++
  (if 1 ∈ m then [if a = 0xed then 1 else 0] else []) ++
  (if 2 ∈ m then [a] else [])

def interval (lo hi b : Int) := Plan.emit (if lo ≤ b ∧ b ≤ hi then 1 else 0)

def table (a b : Int) :=
  let lo := if a = 0xe0 then 0xa0 else 0x80
  let hi := if a = 0xed then 0x9f else 0xbf
  interval lo hi b

def catalog : Catalog Input where
  dimensions := names.length
  cost m := (if 0 ∈ m then 1 else 0) + (if 1 ∈ m then 1 else 0) +
    (if 2 ∈ m then 8 else 0) + (if 3 ∈ m then 4 else 0)
  library m x :=
    menu (view m x.1) 0
      ([interval 0x80 0xbf x.2, interval 0xa0 0xbf x.2, interval 0x80 0x9f x.2] ++
        if 3 ∈ m then [table x.1 x.2] else [])

end App
