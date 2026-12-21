import Chain
import Theseus.Framework.RecursiveView

/-! The same field, product and support rules used by the queue and
owner apply to the two members of each recursive node. -/
noncomputable section
namespace Theseus.Tests.ChainDescription
open Framework.Structural Logic Logic.Indexed Library Library.IntList Iris Iris.BI
open ChainView (shape one two pairStore pairLayout)
local bi (IProp CppGF)

def data (n : Node) : Description Int :=
  Description.field n.data.block 0 .int .live (fun b => ∃ v, b = n.payload v) Value.num

def linkField (n : Node) : Description Addr :=
  Description.field n.next.block 0 ptrTy .live (fun b => ∃ v, b = n.link v) Value.ptr

def element : Description (Node × Addr) := fun (n,a) =>
  .require (n.root ≠ 0)
    (.product (.block n.root (· = n.header) (fun γ => owner γ n.root (.dynamic false) nodeTy 1))
      ((data n n.value).product (linkField n a)))

def description : Nodes shape where
  member := element
  layout := NodeLayout
  blocks n a j := by
    change j ∈ [n.root,n.root+1,n.root+2] ↔ n.owns j
    simp only [List.mem_cons,List.not_mem_nil,or_false,Node.owns]
    omega
  valid m n a := by
    constructor
    · rintro ⟨nz,⟨_,header,rfl⟩,⟨⟨_,vd,⟨v,rfl⟩,_⟩,⟨_,va,⟨p,rfl⟩,_⟩,_⟩,_⟩
      exact ⟨nz,header,⟨v,vd⟩,⟨p,va⟩⟩
    · intro h
      obtain ⟨v,d⟩ := h.data
      obtain ⟨p,l⟩ := h.next
      refine ⟨h.nz,⟨_,h.header,rfl⟩,⟨⟨_,d,⟨v,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,
        ⟨_,l,⟨p,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,?_⟩,?_⟩
      · change ∀ j ∈ [n.root+1], j ∉ [n.root+2]
        simp
      · change ∀ j ∈ [n.root], j ∉ [n.root+1,n.root+2]
        simp
  permission γ n a := by
    apply BIBase.BiEntails.to_eq
    change (element (n,a)).issued γ ⊣⊢ tickets γ (node n a)
    simp only [element,Shape.issued,data,linkField,Description.field,Node.data,Node.next,
      node,tickets,owner,cell]
    constructor
    · iintro ⟨R,⟨O,X⟩,P,Y⟩; iframe
    · iintro ⟨R,O,X,P,Y,-⟩; iframe

variable {m : Memory} {a b : Addr} {xs : List Node} {γ : GName}

theorem layout :
    (description.segment a b xs).Valid m ↔
      (a = shape.front xs b ∧ shape.clear xs b) ∧
      (∀ n ∈ xs, NodeLayout m n) ∧ separated xs := by
  rw [Nodes.segment,Shape.Valid,description.admissible]
  rfl

theorem original : (description.chain .null xs).issued γ = chain γ xs := by
  rw [description.materialize,ChainView.chain_eq]

theorem pair : (description.segment one.loc .null [one,two]).Valid pairStore := by
  refine layout.mpr ⟨⟨rfl,.inl rfl⟩,pairLayout.nodes,?_⟩
  simp [separated,Node.owns,one,two]
  omega

theorem formation :
    (description.segment one.loc two.loc [one]).Valid pairStore ∧
    (description.segment two.loc .null [two]).Valid pairStore ∧
    shape.apart [one] [two] ∧ shape.clear [one] .null :=
  (description.compatible (xs := [one]) (ys := [two])).mp pair

theorem backEdgeRejected :
    ¬(description.segment one.loc one.loc [one,two]).Valid m := by
  intro bad
  exact ChainView.backEdge.2.2 ((shape.clear_append (xs := [one])
    (ys := [two])).mp (layout.mp bad).1.2).1

theorem sharedChildRejected {n : Node} :
    ¬(description.segment n.loc b [n,n]).Valid m := by
  intro bad
  have disjoint := (List.pairwise_cons.mp (layout.mp bad).2.2).1 n (.head _)
  exact disjoint n.root (shape.root n) (shape.root n)

theorem reversal :
    heap γ {} ⊢ |==> (heap γ (reversed pairStore ChainView.receiver [one,two]) ∗
      tickets γ (container ChainView.receiver two.loc) ∗ (description.chain .null [two,one]).issued γ) := by
  rw [original]
  have h := ChainView.equalPayloads (γ := γ)
  rw [ChainView.own_eq] at h
  exact h

#print axioms layout
#print axioms original
#print axioms pair
#print axioms formation
#print axioms backEdgeRejected
#print axioms sharedChildRejected
#print axioms reversal
end Theseus.Tests.ChainDescription
