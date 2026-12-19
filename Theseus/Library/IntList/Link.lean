import Theseus.Library.IntList.Client
import Theseus.Library.IntList.Implementation
import Theseus.Library.IntList.Links
import Theseus.Logic.Normal

/-! Match the native handwritten entry and instantiate the independent
client with the linked implementation. -/
namespace Theseus.Library.IntList
open Caller Logic

def file := source "examples/library/list.cpp"
def input : Input := ⟨7,42,9,20,false,false⟩

theorem entry : Entry program file input := by rfl

theorem complete : Complete program 42 :=
  Client.complete entry (by decide) (by decide) (implementation linked)

theorem verified : VerifiedMain program (· = 42) (fun _ => False) :=
  Client.verify entry (by decide) (by decide) (implementation linked)

theorem safe : NormalResult program 42 := verified.normal

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 42 :=
  verified.only path

end Theseus.Library.IntList
