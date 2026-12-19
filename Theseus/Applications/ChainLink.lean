import Theseus.Applications.ChainAPI
import Theseus.Library.IntList.Client
import Theseus.Library.IntList.Links
import Theseus.Logic.Normal

/-! Supply a new provider to the unmodified public client. -/
namespace Theseus.Applications.Nodes
open Library.IntList Library.IntList.Caller Logic

theorem launch : Entry program (source "examples/library/list.cpp") ⟨7,42,9,20,false,false⟩ := rfl

theorem complete : Complete program 42 :=
  Client.complete launch (by decide) (by decide) (implementation linked)

theorem verified : VerifiedMain program (· = 42) (fun _ => False) :=
  Client.verify launch (by decide) (by decide) (implementation linked)

theorem safe : NormalResult program 42 := verified.normal

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 42 :=
  verified.only path

end Theseus.Applications.Nodes
