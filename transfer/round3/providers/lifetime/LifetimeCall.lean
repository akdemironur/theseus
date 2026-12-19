import LifetimeSubmit

noncomputable section
namespace Transfer.Lifetime
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField
open Iris Iris.BI
local bi (IProp CppGF)

theorem perform {p : Program} (link : Header.Linked library p) : Class.IntCall p rep request := by
  constructor
  intro i l id pos arg a n x fit _ room m γ k vs h loc size _ _ ordinary
  subst n
  change Ready m a at h
  refine Invocation.unary (v := .num x) ?_
    (Object.addressOf (Eval.var loc) h.access.direct.address) ?_
  · intro _ _ _ given
    have change := h.afterCall x
    have update := transfer (γ := γ) h change.patch change.source
    refine Rule.lift (exit := .value .unit) (out := post m a x)
      (invoke link h room given ordinary) ?_
    iintro H
    imod update $$ H with ⟨W,A⟩
    imodintro
    iframe W
    isplitl []
    · ipureintro
      have rt : (post m a x).constantFloor = none := by
        simpa [Memory.constantFloor,change.scopes] using h.runtime
      exact ⟨rfl,rfl,change.scopes,rt,change.patch⟩
    iexact A
  · rw [← Indexed.Automatic.Site.literal_int arg fit]
    exact Eval.lit

end Transfer.Lifetime
