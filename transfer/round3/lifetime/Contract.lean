import Theseus.Framework.Automatic.PublicClass

namespace Transfer.Lifetime
open Theseus Theseus.Framework.Automatic

abbrev Model := Option (Nat × Int)

def shape : Class.Shape Model where
  name := "Interlock"
  ctor := "_ZN9InterlockC1Ev"
  dtor := "_ZN9InterlockD1Ev"
  initial _ := none
  reserve := 3
  members root state := (root + 1) :: (state.map Prod.fst).toList
  cleanup _ := 1

def request : Class.Unary Model where
  name := "_ZN9Interlock7requestEi"
  allowed _ _ := true
  result _ _ := .unit
  update n state tag := if state.isNone then some (n + 3, tag) else none
  cost _ _ := 4

def active : Class.Observer Model where
  name := "_ZNK9Interlock6activeEv"
  allowed _ := true
  result state := boolean state.isSome
  cost _ := 1

end Transfer.Lifetime
