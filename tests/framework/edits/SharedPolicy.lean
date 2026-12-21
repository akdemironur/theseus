import PolicyInput
import Shared

namespace Count.Replay.PolicyOnly
open Theseus Theseus.Framework Theseus.Framework.Revalidate Theseus.Framework.Dependencies

/-- For this exact focused plan a successful match supplies every input
    of the role. The positive source fact supplies the occurrence, and
    all three checked focuses still have to exist in the current program. -/
theorem attach (a : Args) (cfg : Revalidate.Policy) (h : Plan.Matches (now a cfg) (prior a)) :
    Fact 1 Pair.editA ⟨``Pair.editA,[1,1,0,0]⟩ selected.key (.replay (now a cfg) (prior a)) := by
  have base := Shared.A.reads a
  refine ⟨rfl,base.origin,rfl,.inl (.inl ⟨rfl,rfl⟩),h.sealed,h.binds,h.subst,?_⟩
  rw [← h.reads]
  exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩,rfl,rfl⟩

/-- Read the second search leaf via the role rather than comparing rule counts. -/
theorem policyRead (a : Args) (cfg : Revalidate.Policy)
    (h : Fact 1 Pair.editA ⟨``Pair.editA,[1,1,0,0]⟩ selected.key
      (.replay (now a cfg) (prior a))) : cfg = policy :=
  congrArg (fun x : plan.Inputs => x.2.2.2) h.matches.reads

theorem projected (a : Args) : Exact a := by
  intro cfg
  constructor
  · intro h
    exact policyRead a cfg (attach a cfg h)
  · rintro rfl
    exact (Shared.A.reads a).matches

theorem roleControls (a : Args) : Controls a := exercise (projected a)

/-- Corrupt just one policy read while retaining the old sites, answer,
    argument and substitution. No single current policy can explain it. -/
def patched (a : Args) (l r : Revalidate.Policy) : Plan.Receipt Args plan :=
  let old := prior a
  {old with inputs := (old.inputs.1, old.inputs.2.1, l, r)}

def Inconsistent (a : Args) (l r : Revalidate.Policy) : Prop :=
  ∀ cfg, (¬ Plan.Matches (now a cfg) (patched a l r)) ∧
    ¬ Fact 1 Pair.editA ⟨``Pair.editA,[1,1,0,0]⟩ selected.key
      (.replay (now a cfg) (patched a l r))

theorem inconsistent (a : Args) {l r : Revalidate.Policy} (bad : l ≠ r) : Inconsistent a l r := by
  intro cfg
  constructor
  · intro h
    have x : cfg = l := congrArg (fun v : plan.Inputs => v.2.2.1) h.reads
    have y : cfg = r := congrArg (fun v : plan.Inputs => v.2.2.2) h.reads
    exact bad (x.symm.trans y)
  · intro h
    have both : Reads (now a cfg) plan (patched a l r).inputs := h.evidence.2.2.2.2.2
    have x : cfg = l := both.2.2.1
    have y : cfg = r := both.2.2.2
    exact bad (x.symm.trans y)

theorem splitPolicy (a : Args) :
    patched a policy policy = prior a ∧
    Inconsistent a policy (raiseAt 0) ∧ Inconsistent a (raiseAt 0) policy :=
  ⟨rfl, inconsistent a (by decide), inconsistent a (by decide)⟩

#print axioms projected
#print axioms roleControls
#print axioms inconsistent
#print axioms splitPolicy
end Count.Replay.PolicyOnly
