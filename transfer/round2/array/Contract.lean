import Theseus.Framework.Automatic.PublicClass

namespace Transfer
open Theseus.Framework.Automatic

namespace Array

abbrev Model := Int × Int

def shape : Class.Shape Model where
  name := "BandLatch"
  ctor := "_ZN9BandLatchC1Ev"
  dtor := "_ZN9BandLatchD1Ev"
  initial _ := (0, 0)
  reserve := 3
  members root _ := [root + 1]
  cleanup _ := 1

def submit : Class.Unary Model where
  name := "_ZN9BandLatch6submitEi"
  allowed _ _ := true
  result _ _ := .unit
  update _ s x := if 9 < x then (s.1, x) else (x, s.2)
  cost _ _ := 2

def current : Class.Observer Model where
  name := "_ZNK9BandLatch7currentEv"
  allowed _ := true
  result s := .num (if 0 < s.1 then s.1 else s.2)
  cost _ := 1

end Array
end Transfer
