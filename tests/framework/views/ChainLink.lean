import ChainDescription
import Theseus.Applications.ChainAPI

/-! Link the structural view without passing through either complete
    dispatch theorem. Physical liveness contains individual layouts.
    Exclusivity belongs to the spatial assertion and cannot be assumed
    from the pure liveness premise. -/
noncomputable section
namespace Theseus.Tests.ChainDescription
open Framework.Structural Logic Library Library.IntList Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {s : Site} {xs : List Node} {p : Program}

def resources (γ : GName) (s : Site) (xs : List Node) := iprop(
  tickets γ (container s (top xs)) ∗ (description.chain .null xs).issued γ)

theorem realization : resources = representation := by
  funext γ s xs
  rw [resources,original,representation]

theorem frame (live : Layout m s xs)
    (keep : ∀ j, footprint s xs j → out.blocks[j]? = m.blocks[j]?) :
    Layout out s xs := by
  obtain ⟨x,hx⟩ := live.field
  refine ⟨live.nz,(keep _ (.inl ?_)).trans live.header,⟨x,(keep _ (.inl ?_)).trans hx⟩,?_⟩
  · simp [Site.owns]
  · simp [Site.owns,Site.field]
  · intro n hn
    have now := (description.valid m n .null).mpr (live.nodes n hn)
    apply (description.valid out n .null).mp
    exact now.preserve fun j hj => keep j
      (.inr ⟨n,hn,(description.blocks n .null j).mp hj⟩)

def generated : View := {concrete with
  own := resources
  frame := fun h keep guard runtime => ⟨frame h.1 keep,guard,runtime⟩
  disjoint := by
    rw [realization]
    exact representation.disjoint}

theorem generated_eq : generated = concrete := by
  have ext (u v : View) (live : u.live = v.live) (same : u.own = v.own) : u = v := by
    cases u; cases v; cases live; cases same; rfl
  exact ext _ _ rfl realization

theorem checked (link : Header.Linked library p) : Spec p generated := by
  rw [generated_eq]
  refine ⟨Applications.Nodes.construct link,?_,Applications.Nodes.destroy link⟩
  intro op
  cases op with
  | empty => exact Applications.Nodes.empty link
  | push x => exact Applications.Nodes.push link x
  | pop a g old => exact Applications.Nodes.pop link a g old
  | reverse => exact ChainView.reverseDerived link
  | clear => exact Applications.Nodes.clear link

theorem client : VerifiedMain program (· = 42) (fun _ => False) :=
  Client.verify entry (by decide) (by decide) (checked linked)

#print axioms realization
#print axioms frame
#print axioms generated_eq
#print axioms checked
#print axioms client

end Theseus.Tests.ChainDescription
