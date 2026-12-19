import Theseus.Framework.Automatic.PublicClass

namespace Transfer
open Theseus.Framework.Automatic

namespace Record

abbrev Model := Int × Int

def shape : Class.Shape Model where
  name := "RecordPair"
  ctor := "_ZN10RecordPairC1Ev"
  dtor := "_ZN10RecordPairD1Ev"
  initial _ := (0, 0)
  reserve := 3
  members root _ := [root + 1]
  cleanup _ := 1

def offer : Class.Unary Model where
  name := "_ZN10RecordPair5offerEi"
  allowed _ _ := true
  result _ _ := .unit
  update _ s x := if s.1 < x then (x, s.1) else s
  cost _ _ := 2

def prior : Class.Observer Model where
  name := "_ZNK10RecordPair5priorEv"
  allowed _ := true
  result s := .num s.2
  cost _ := 1

end Record
end Transfer
