import PublicEntry

noncomputable section
namespace PublicCalls
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.RollbackTrace Iris Iris.BI
local bi (IProp CppGF)

theorem Complete.observes {p : Program} {r : Result} {w : Word} {o : Outcome}
    (run : Complete p r) (path : Walk p .all (initial p) w (.final o)) :
    w = r.events 1 ∧ o = .normal r.value := by
  let claim : Logic.Post := fun events outcome =>
    iprop(⌜events = r.events 1 ∧ outcome = .normal r.value⌝)
  refine closed_post (Φ := claim) ?_ path (BIBase.Entails.refl _)
  intro γ
  apply run
  intro out change
  have empty : out.actions = [] := by
    simp [Memory.actions,change.scopes,base,Memory.enter,Memory.interleaveExits]
  have prior : out.leave.actions = [] := by
    simp [Memory.actions,Memory.leave,change.scopes,base,Memory.enter,Memory.interleaveExits]
  apply To.wp (Arguments.jumpScope empty)
  apply To.wp (Arguments.mainReturn prior)
  apply wp_end
  iintro _
  unfold claim
  ipureintro
  exact ⟨rfl,rfl⟩

#print axioms Complete.observes
end PublicCalls
