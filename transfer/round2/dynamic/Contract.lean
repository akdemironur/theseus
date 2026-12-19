import Theseus.Framework.Automatic.PublicClass

namespace Transfer.Dynamic
open Theseus Theseus.Framework.Automatic

abbrev Model := Option (Nat × Int)

def shape : Class.Shape Model where
  name := "Echo"
  ctor := "_ZN4EchoC1Ev"
  dtor := "_ZN4EchoD1Ev"
  initial _ := none
  reserve := 3
  members root state := (root + 1) :: (state.map Prod.fst).toList
  cleanup _ := 1

def record : Class.Unary Model where
  name := "_ZN4Echo6recordEi"
  allowed _ _ := true
  result _ _ := .unit
  update n state x :=
    match state with
    | none => some (n + 3, x)
    | some (j, value) => if value = x then none else some (j, x)
  cost state _ := if state.isNone then 4 else 2

def waiting : Class.Observer Model where
  name := "_ZNK4Echo7waitingEv"
  allowed _ := true
  result state := boolean state.isSome
  cost _ := 1

end Transfer.Dynamic
