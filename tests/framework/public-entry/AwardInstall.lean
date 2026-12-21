import AwardOpen
import Theseus.Applications.Award
import Theseus.Library.Tutorial.Program

namespace AwardCase
open Theseus Logic Library.Tutorial

theorem linked : VerifiedMain program (· = 42) (fun _ => False) :=
  caller rfl (Applications.award (by constructor <;> first | rfl | decide +kernel))

end AwardCase
