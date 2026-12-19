import Theseus.Applications.ReferenceClient

namespace Theseus.Applications
open Logic

/-- The original contract places the input after the continuation and
    heap parameters and works even without the canonicality premise. -/
theorem referenceClient (spec : BumpSpec reference) :
    VerifiedMain reference (· = 82) (fun _ => False) :=
  referenceCaller fun n fit room γ i k vs m a g _ => spec γ i k vs m a g n fit room

end Theseus.Applications
