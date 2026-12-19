import Theseus.Library.IntList.Representation

/-! A call may publish fresh node blocks or return storage to the
machine. Exchanging the complete representation preserves independent
lists and any other allocations outside the invocation's footprint. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {s : Site} {a : Addr} {n : Node} {xs ys : List Node}
  {phase : Phase} {γ : GName}

theorem node.covers (l : NodeLayout m n) : Covers m (node n a) n.owns := by
  intro k e h mem
  have pos : k.1 = n.root ∨ k.1 = n.data.block ∨ k.1 = n.next.block := by
    unfold Node.owns at mem
    simp only [Node.data,Node.next]
    omega
  simp only [node,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases pos with root|data|next
  · exact .inl (h.record root l.header rfl)
  · obtain ⟨_,block⟩ := l.data
    rcases h.single data block rfl with r|r
    · exact .inr (.inl r)
    · exact .inr (.inr (.inl r))
  · obtain ⟨_,block⟩ := l.next
    exact .inr (.inr (.inr (h.single next block rfl)))

theorem nodes.covers (l : ∀ n ∈ xs, NodeLayout m n) : Covers m (nodes xs) (inside xs) := by
  induction xs with
  | nil => exact fun _ _ _ mem => (inside_nil mem).elim
  | cons n xs ih =>
    intro k e ok mem
    exact (node.covers (a := top xs) (l _ (.head _))).append
      (ih (fun a ha => l a (.tail _ ha))) _ _ ok (inside_cons.mp mem)

theorem container.covers (l : Layout m s xs phase) : Covers m (container s a) s.owns := by
  intro k e h mem
  have pos : k.1 = s.root ∨ k.1 = s.field.block := by
    unfold Site.owns at mem
    simp only [Site.field]
    omega
  simp only [container,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases pos with root|field
  · exact .inl (h.record root l.header rfl)
  · obtain ⟨_,block⟩ := l.field
    exact .inr (h.single field block rfl)

theorem resources.covers (l : Layout m s xs phase) : Covers m (resources s xs) (footprint s xs) :=
  (container.covers l).append (nodes.covers l.nodes)

theorem representation.exchange (l : Layout m s xs phase) (post : Ready out s ys phase)
    (source : ∀ j, inside ys j → inside xs j ∨ m.blocks.size ≤ j)
    (preserve : ∀ j, j < m.blocks.size → ¬footprint s xs j → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ representation γ s xs ⊢ |==> (heap γ out ∗ representation γ s ys) := by
  have publish := heap.exchange (γ := γ) (resources.covers l)
    (resources.unique.mpr ⟨post.sep,post.distinct⟩)
    (fun _ _ h => resources.valid post h)
    (fun _ h => (resources.member h).elim (fun h => .inl (.inl h))
      (fun h => (source _ h).imp_left Or.inr)) preserve post.runtime
  iintro ⟨W,R⟩
  ihave T := representation.tickets_iff.1 $$ R
  imod publish $$ [$W $T] with ⟨W,T⟩
  imodintro
  ihave R := representation.tickets_iff.2 $$ T
  iframe

theorem representation.retire (l : Layout m s xs)
    (preserve : ∀ j, j < m.blocks.size → ¬footprint s xs j → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) :
    heap γ m ∗ representation γ s xs ⊢ |==> heap γ out := by
  have consume := heap.exchange (γ := γ) (ys := []) (resources.covers l) (by simp)
    (by simp) (by simp) preserve rt
  iintro ⟨W,R⟩
  ihave T := representation.tickets_iff.1 $$ R
  imod consume $$ [$W $T] with ⟨W,-⟩
  imodintro
  iexact W

end Theseus.Library.IntList
