import Theseus.Logic.Linking
import Theseus.Logic.Specs
import Theseus.Logic.Bump

noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

/-- The ghost token and the machine interpretation jointly establish
the physical side conditions needed by the body. -/
theorem bump_spec {p : Program} (body : Bump p) : BumpSpec p := by
  intro γ i k vs m a g n fits room
  apply Triple.inspect (agreement γ m a g n)
  rintro ⟨b,has,rfl⟩
  refine Triple.lift (e := .value (.num (n+1))) (m' := putInt m a b (n+1))
    (body i k vs m a b n has fits room) ?_
  unfold intPost
  iintro H
  imod write_point has (n+1) $$ H with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,⟨b,has,rfl⟩,rfl⟩

theorem ref_spec : BumpSpec reference := bump_spec reference_bump

end Theseus.Logic
