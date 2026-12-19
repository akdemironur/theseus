import Theseus.Library.IntList.Ownership

/-! The structural precondition leaves all pointer and payload values open.
Agreement with the recursive spatial predicate recovers the exact chain,
including the links and their distinct ownership. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {s : Site} {a : Addr} {n : Node} {xs ys : List Node} {γ : GName}
  {k : Key} {e : Entry} {phase : Phase}

theorem node.valid (h : NodeAt m n a) (mem : (k,e) ∈ node n a) : Valid m k e := by
  simp only [node,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := n.header) ⟨h.nz,h.header,rfl,rfl,rfl⟩
  · exact .allocation (b := n.payload _) ⟨h.data.nz,h.data.present,rfl,rfl,rfl⟩
  · exact .element h.data
  · exact .allocation (b := n.link _) ⟨h.next.nz,h.next.present,rfl,rfl,rfl⟩
  · exact .element h.next

theorem nodes.valid (h : Chain m xs) (mem : (k,e) ∈ nodes xs) : Valid m k e := by
  induction h with
  | nil => contradiction
  | cons here _ ih =>
    rw [nodes,List.mem_append] at mem
    exact mem.elim (node.valid here) ih

theorem resources.valid (h : Ready m s xs phase) (mem : (k,e) ∈ resources s xs) : Valid m k e := by
  rw [resources,List.mem_append] at mem
  rcases mem with mem | tail
  · simp only [container,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .allocation (b := s.header phase) ⟨h.nz,h.header,rfl,rfl,rfl⟩
    · exact .allocation (b := s.member _) ⟨h.field.nz,h.field.present,rfl,rfl,rfl⟩
    · exact .element h.field
  · exact nodes.valid h.chain tail

private theorem slot_at {t : Ty} {v : Value}
    (ok : Valid m (cellKey a) (.cell 0 t .live v)) :
    ∃ b, Slot m a b 0 t .live v := by
  cases a
  cases ok with
  | @element _ b _ _ _ _ slot => exact ⟨b,slot⟩

private theorem member_slot {root i j : Nat} {t : Ty} {v : Value}
    (loc : ∃ w, m.blocks[j]? = some (some (memberBlock root i t w)))
    (ok : Valid m (cellKey ⟨j,0⟩) (.cell 0 t .live v)) :
    Slot m ⟨j,0⟩ (memberBlock root i t v) 0 t .live v := by
  obtain ⟨b,slot⟩ := slot_at ok
  obtain ⟨w,hw⟩ := loc
  cases Option.some.inj (Option.some.inj (slot.present.symm.trans hw))
  have eq : w = v := slot.stored
  subst w
  exact slot

theorem node.read (l : NodeLayout m n) (ok : ∀ k e, (k,e) ∈ node n a → Valid m k e) :
    NodeAt m n a := by
  refine ⟨l.nz,l.header,member_slot l.data (ok _ _ ?_),member_slot l.next (ok _ _ ?_)⟩ <;>
    simp [node,Node.data,Node.next]

theorem nodes.read (l : ∀ n ∈ xs, NodeLayout m n)
    (ok : ∀ k e, (k,e) ∈ nodes xs → Valid m k e) : Chain m xs := by
  induction xs with
  | nil => exact .nil
  | cons n xs ih =>
    simp only [nodes,List.mem_append] at ok
    exact .cons (node.read (l _ (.head _)) (fun k e h => ok k e (.inl h)))
      (ih (fun a ha => l a (.tail _ ha)) (fun k e h => ok k e (.inr h)))

theorem representation.ready (l : Layout m s xs phase) :
    heap γ m ∗ representation γ s xs ⊢ ⌜Ready m s xs phase⌝ := by
  unfold heap
  iintro ⟨W,R⟩
  ihave T := representation.tickets_iff.1 $$ R
  ihave %keys := tickets.nodup $$ T
  ihave %ok := tickets.valid (P := Valid m) $$ [$W $T]
  ipureintro
  obtain ⟨sep,distinct⟩ := resources.unique.mp keys
  simp only [resources,List.mem_append] at ok
  exact ⟨l.nz,l.header,member_slot l.field (ok _ _ (.inl (by simp [container,Site.field]))),
    nodes.read l.nodes (fun k e h => ok k e (.inr h)),sep,distinct⟩

theorem representation.acyclic (l : Layout m s xs) :
    heap γ m ∗ representation γ s xs ⊢
      ⌜∀ a, reaches m (top xs) a → ∀ k, ¬Path m (k+1) a a⌝ := by
  iintro H
  ihave %ok := representation.ready l $$ H
  ipureintro
  exact fun _ h _ => ok.acyclic h

theorem representation.finite (l : Layout m s xs) :
    heap γ m ∗ representation γ s xs ⊢
      ⌜(∀ a k, Path m k (top xs) a → k ≤ xs.length) ∧ Path m xs.length (top xs) .null⌝ := by
  iintro H
  ihave %ok := representation.ready l $$ H
  ipureintro
  exact ⟨fun _ _ p => ok.chain.finite p,ok.chain.to_null⟩

end Theseus.Library.IntList
