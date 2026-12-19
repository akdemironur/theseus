import Theseus.Library.Mini.Client
import Theseus.Library.Mini.ClientSource
import Theseus.Library.Mini.Implementation
import Theseus.Library.Mini.Links

/-! Instantiate the open proof with the source-level main and linked
method contracts. The derivation has no evaluator or fuel premise. -/
namespace Theseus.Library.Mini

theorem clientVerified : Logic.VerifiedMain program (· = 42) (fun _ => False) :=
  Caller.verify clientEntry clientValid (implementation linked)

end Theseus.Library.Mini
