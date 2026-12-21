import PolicyInput

namespace Count.Replay.PolicyOnly
open Theseus Theseus.Framework Theseus.Framework.Revalidate

theorem specialized (a : Args) : Exact a := by
  intro cfg
  constructor
  · intro h
    exact congrArg (fun x : plan.Inputs => x.2.2.1) h.reads
  · rintro rfl
    exact ⟨fixed _ _,rfl,rfl,rfl⟩

theorem directControls (a : Args) : Controls a := exercise (specialized a)

#print axioms specialized
#print axioms directControls
end Count.Replay.PolicyOnly
