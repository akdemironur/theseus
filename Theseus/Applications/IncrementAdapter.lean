import Theseus.Applications.Increment

/-! Recover the original reference implementation and public lifting theorem
by changing the binder order. Neither uses the old implementation. -/
namespace Theseus.Applications
open Logic Framework

theorem reference_bump : Bump reference :=
  fun i k vs m a b n live fits room => increment n fits room i k vs m a b live

theorem bump_spec {p : Program} (body : Bump p) : BumpSpec p := by
  intro γ i k vs m a g n fits room
  have step : Write p "bump" n (n + 1) (n + 1) :=
    fun j tail stack mem addr block live => body j tail stack mem addr block n live fits room
  exact step.spec γ i k vs m a g

theorem reference_spec : BumpSpec reference := bump_spec reference_bump

end Theseus.Applications
