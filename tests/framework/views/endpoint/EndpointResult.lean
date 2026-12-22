import EndpointExit

/-! Adequacy for a machine fragment starting at the current cut.
    The authority for its resources can be issued before the prefix. -/
noncomputable section
namespace Theseus.Tests.QueueEndpoint.Sample
open Library Logic Iris Iris.BI RollbackTrace
local stepindex Nat
local bi (IProp CppGF)

variable {p : Program} {V : Queue.View} {s : State} {m : Memory} {o : Outcome}

theorem atCut {Q : Int → Prop} {T : String → Prop}
    (proof : ∀ γ, iprop(world γ m ⊢ wp p s [] (results Q T)))
    (path : Reaches p .all s (.final o)) : Logic.allowed Q T o := by
  obtain ⟨w,steps⟩ := Logic.observed path
  obtain ⟨n,entails⟩ := wp_walk (w := []) (Φ := results Q T)
    (φ := Logic.allowed Q T o) steps .rfl
  apply pure_soundness (PROP := Assertion)
  apply laterN_soundness (n := n)
  refine (show iprop(⊢ |==> ▷^[n] ⌜Logic.allowed Q T o⌝) from ?_).trans bupd_elim
  imod (Logic.allocate m) with ⟨%γ,H⟩
  imodintro
  iapply (proof γ).trans entails $$ H

def startAt (p : Program) (V : Queue.View) : State :=
  .live (runCode p V exitCode) [] localScope.before

theorem onlyNine (use : Contract p V) (path : Reaches p .all (startAt p V) (.final o)) :
    o = .normal 9 := by
  have ok := atCut (m := site.before) (Q := fun x => x = 9) (T := fun _ => False)
    (fun _ => observed use) path
  cases o with
  | normal x => exact congrArg Outcome.normal ok
  | fault | terminated => exact False.elim ok

#print axioms atCut
#print axioms onlyNine
end Theseus.Tests.QueueEndpoint.Sample
