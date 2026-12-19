import Theseus.Framework.Automatic.PublicClass

namespace Transfer
open Theseus.Framework.Automatic

namespace Array

abbrev Model := Int × Int

def shape : Class.Shape Model where
  name := "PairFold"
  ctor := "_ZN8PairFoldC1Ev"
  dtor := "_ZN8PairFoldD1Ev"
  initial _ := (0, 0)
  reserve := 3
  members root _ := [root + 1]
  cleanup _ := 1

def feed : Class.Unary Model where
  name := "_ZN8PairFold4feedEi"
  allowed _ x := decide (0 ≤ x ∧ x ≤ 1073741823)
  result _ _ := .unit
  update _ s x := if 0 < s.1 then (0, s.1 + x) else (x, s.2)
  cost _ _ := 2

def total : Class.Observer Model where
  name := "_ZNK8PairFold5totalEv"
  allowed _ := true
  result s := .num s.2
  cost _ := 1

end Array
end Transfer
