import M20Outcomes
import Witness

namespace App
open Theseus Library.Mini.Self

theorem result : Claim program := by
  refine ⟨realizable, ?_⟩
  intro xs b d m s q i k vs order stack valid entry caller gathered
  obtain ⟨_,_,path,post⟩ := run valid entry caller gathered i
  refine ⟨Behavior.exists_run _ _, ?_⟩
  intro ρ execution
  obtain ⟨n,steps,last,word⟩ := prefix_of_segment path ρ execution
  exact ⟨n,steps,by rw [last,word]; exact post⟩

end App
