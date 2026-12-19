import Theseus.Applications.SeriesResults
import Theseus.Library.Mini.HistoryResults

/-! Compare the checked declarations here, outside the client import boundary. -/
open Theseus Library.Mini
example : type_of% (@History.verify) := @Applications.Series.verify
example : type_of% (@History.complete) := by
  intro p c g a b pos lines h ok valid room calls spec
  exact Applications.Series.close (probe := none) h ok valid room trivial calls spec
example : type_of% (@History.linked) := @Applications.Series.linked
example : type_of% (@History.clientVerified) := @Applications.Series.clientVerified
example : type_of% (@History.clientNormal) := @Applications.Series.clientNormal
example : type_of% (@History.witness) := @Applications.Series.witness
example : type_of% (@History.exactResult) := @Applications.Series.exactResult
example : type_of% (@History.reject_previous) := @Applications.Series.reject_previous
