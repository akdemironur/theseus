import Theseus.Applications.ReferenceClientAdapter
import Theseus.Logic.Linking
import Theseus.Applications.PenaltyClient
import Theseus.Applications.AwardClient
import Theseus.Applications.DialClient
import Theseus.Applications.SignedClient
import Theseus.Applications.IncrementAdapter
import Theseus.Applications.Penalty
import Theseus.Applications.Award
import Theseus.Applications.Dial
import Theseus.Applications.Signed
import Theseus.Logic.Normal

/-! Discharge all contract assumptions after checking the open clients. -/
namespace Theseus.Applications
open Logic

theorem referenceVerified : VerifiedMain reference (· = 82) (fun _ => False) :=
  Linked.link reference_bump bump_spec referenceClient

theorem penaltyVerified : VerifiedMain Trial.program (· = 27) (fun _ => False) :=
  penaltyCaller penalty

theorem awardLinked : Header.Linked Library.Tutorial.library Library.Tutorial.program := by
  constructor <;> first | rfl | decide

theorem awardVerified : VerifiedMain Library.Tutorial.program (· = 42) (fun _ => False) :=
  awardCaller (award awardLinked)

theorem dialVerified : VerifiedMain Trial.Dial.program (· = 15) (fun _ => False) :=
  dialCaller rotate

theorem signedVerified : VerifiedMain signedProgram (· = 20) (fun _ => False) :=
  signedCaller signedUpdate

theorem referenceSafe : NormalResult reference 82 := referenceVerified.normal
theorem penaltySafe : NormalResult Trial.program 27 := penaltyVerified.normal
theorem awardSafe : NormalResult Library.Tutorial.program 42 := awardVerified.normal
theorem dialSafe : NormalResult Trial.Dial.program 15 := dialVerified.normal
theorem signedSafe : NormalResult signedProgram 20 := signedVerified.normal

end Theseus.Applications
