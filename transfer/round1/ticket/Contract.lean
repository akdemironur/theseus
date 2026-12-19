import Theseus.Framework.Automatic.PublicClass

namespace Transfer
open Theseus Theseus.Framework.Automatic

namespace Ticket

abbrev Model := Option (Nat × Int)

def shape : Class.Shape Model where
  name := "Ticket"
  ctor := "_ZN6TicketC1Ev"
  dtor := "_ZN6TicketD1Ev"
  initial _ := none
  reserve := 3
  members root state := (root + 1) :: (state.map Prod.fst).toList
  cleanup _ := 1

def exchange : Class.Unary Model where
  name := "_ZN6Ticket8exchangeEi"
  allowed _ _ := true
  result _ _ := .unit
  update n state x :=
    if x > 0 then some (n + 3, x)
    else if x = 0 then none
    else state
  cost _ x := if x > 0 then 4 else 2

def vacant : Class.Observer Model where
  name := "_ZNK6Ticket6vacantEv"
  allowed _ := true
  result state := boolean state.isNone
  cost _ := 1

end Ticket
end Transfer
