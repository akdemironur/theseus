import GrowthClient
import GrowthProvider

namespace GrowthReplay
open Theseus Library.Mini

theorem closed : Caller.Complete program 42 := runClient (install linked)

theorem verified : Logic.VerifiedMain program (· = 42) (fun _ => False) := closed.verified

#print axioms verified
end GrowthReplay
