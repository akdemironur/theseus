import Theseus.Framework.Automatic.PublicClass

namespace Transfer.Lag
open Theseus Theseus.Framework.Automatic

abbrev Node := Nat × Int
abbrev Model := Option Node × Option Node

def legal : Model → Prop
  | (none, none) => True
  | (none, some (_, x)) => Logic.Fits x
  | (some _, none) => False
  | (some (j, x), some (k, y)) => j < k ∧ Logic.Fits x ∧ Logic.Fits y

def shape : Class.Shape Model where
  name := "Lag"
  ctor := "_ZN3LagC1Ev"
  dtor := "_ZN3LagD1Ev"
  initial _ := (none, none)
  reserve := 4
  members root s := [root + 1, root + 2] ++ (s.1.map Prod.fst).toList ++ (s.2.map Prod.fst).toList
  cleanup _ := 1

def sample : Class.Unary Model where
  name := "_ZN3Lag6sampleEi"
  allowed _ _ := true
  result _ _ := .unit
  update n s x := (s.2, some (n + 3, x))
  cost _ _ := 4

def ready : Class.Observer Model where
  name := "_ZNK3Lag5readyEv"
  allowed _ := true
  result s := boolean s.1.isSome
  cost _ := 1

end Transfer.Lag
