import Theseus.Framework.Automatic.PublicClass

namespace Transfer
open Theseus Theseus.Framework.Automatic

namespace Lifetime

abbrev Model := Option (Nat × Int)

def shape : Class.Shape Model where
  name := "Deposit"
  ctor := "_ZN7DepositC1Ev"
  dtor := "_ZN7DepositD1Ev"
  initial _ := none
  reserve := 3
  members root state := (root + 1) :: (state.map Prod.fst).toList
  cleanup _ := 1

def submit : Class.Unary Model where
  name := "_ZN7Deposit6submitEi"
  allowed _ _ := true
  result _ _ := .unit
  update n state cents := if cents > 9 then some (n + 3, cents) else state
  cost _ _ := 4

def unfunded : Class.Observer Model where
  name := "_ZNK7Deposit8unfundedEv"
  allowed _ := true
  result state := boolean state.isNone
  cost _ := 1

end Lifetime
end Transfer
