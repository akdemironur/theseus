import Theseus.Framework.Automatic.PublicClass

namespace Transfer.Dynamic
open Theseus Theseus.Framework.Automatic

abbrev Node := Nat × Int
abbrev Model := Option Node × Option Node

def legal : Model → Prop
  | (none, none) => True
  | (some (_, x), none) => 0 < x ∧ x ≤ 49 ∧ Logic.Fits x
  | (none, some (_, y)) => 49 < y ∧ Logic.Fits y
  | (some (j, x), some (k, y)) =>
    j ≠ k ∧ 0 < x ∧ x ≤ 49 ∧ Logic.Fits x ∧ 49 < y ∧ Logic.Fits y

def shape : Class.Shape Model where
  name := "Gauge"
  ctor := "_ZN5GaugeC1Ev"
  dtor := "_ZN5GaugeD1Ev"
  initial _ := (none, none)
  reserve := 4
  members root s := [root + 1, root + 2] ++ (s.1.map Prod.fst).toList ++ (s.2.map Prod.fst).toList
  cleanup _ := 1

def mark : Class.Unary Model where
  name := "_ZN5Gauge4markEi"
  allowed _ _ := true
  result _ _ := .unit
  update n s x :=
    if x > 49 then (s.1, some (n + 3, x))
    else if x > 0 then (some (n + 3, x), s.2)
    else s
  cost _ x := if x > 0 then 4 else 2

def covered : Class.Observer Model where
  name := "_ZNK5Gauge7coveredEv"
  allowed _ := true
  result s := boolean (s.1.isSome && s.2.isSome)
  cost _ := 1

end Transfer.Dynamic
