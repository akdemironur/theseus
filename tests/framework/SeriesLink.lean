import SeriesOpen
import Theseus.Applications.Mixed.ClassProviders
import Theseus.Applications.ChainAPI
import Theseus.Logic.Normal

namespace Series
open Theseus Theseus.Applications Theseus.Library

theorem linked : Header.Linked IntList.library list := by
  constructor <;> first | rfl | decide

theorem verified : Logic.VerifiedMain list (· = 23) (fun _ => False) := by
  obtain ⟨storage,start,change,read⟩ := Mixed.Chains.laws (Nodes.implementation linked)
  exact (branch storage start change read).verified

theorem safe : Logic.NormalResult list 23 := verified.normal

end Series
