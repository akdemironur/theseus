import SeriesList
import SeriesStamp
import Theseus.Applications.Mixed.ClassModels
import Theseus.Framework.Automatic.Series

namespace Series
open Theseus Theseus.Framework.Automatic Theseus.Applications.Mixed

def shape : Class.Shape Int where
  name := "Stamp"
  ctor := "_ZN5StampC1Ev"
  dtor := "_ZN5StampD1Ev"
  initial _ := 0
  reserve := 3
  members root _ := [root + 1]
  cleanup _ := 1

def assign : Class.Unary Int where
  name := "_ZN5Stamp3setEi"
  allowed _ _ := true
  result _ _ := .unit
  update _ _ x := x
  cost _ _ := 2

def delta : Class.Observer Int where
  name := "_ZNK5Stamp5applyEv"
  allowed _ := true
  result x := .num x
  cost _ := 1

theorem direct {V : Class.Realization shape}
    (storage : WithInt stamp (Class.table V))
    (start : Class.DefaultCtor stamp V)
    (change : Class.IntCall stamp V assign)
    (read : Class.Query stamp V delta) :
    Complete stamp 42 := by
  cpp_series storage start change read

theorem branch {V : Class.Realization Chains.shape}
    (storage : WithInt list (Class.table V))
    (start : Class.DefaultCtor list V)
    (change : Class.IntCall list V Chains.insert)
    (read : Class.Query list V Chains.vacant) :
    Complete list 23 := by
  cpp_series storage start change read

end Series
