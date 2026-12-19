import Theseus.Library.IntList.Reach
import Theseus.Logic.BatchAgreement
import Theseus.Logic.Transfer

/-! Every owned root or member grants its own allocation permission.
Each scalar member also grants the live value permission at index zero. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def container (s : Site) (a : Addr) : Batch :=
  [(ownerKey s.root,.owner .auto ty 1),
   (ownerKey s.field.block,.owner .member ptrTy 1),
   (cellKey s.field,.cell 0 ptrTy .live (.ptr a))]

def node (n : Node) (a : Addr) : Batch :=
  [(ownerKey n.root,.owner (.dynamic false) nodeTy 1),
   (ownerKey n.data.block,.owner .member .int 1),
   (cellKey n.data,.cell 0 .int .live (.num n.value)),
   (ownerKey n.next.block,.owner .member ptrTy 1),
   (cellKey n.next,.cell 0 ptrTy .live (.ptr a))]

def nodes : List Node → Batch
  | [] => []
  | n::xs => node n (top xs) ++ nodes xs

def resources (s : Site) (xs : List Node) := container s (top xs) ++ nodes xs

/-- A recursive separating conjunction. The links themselves carry the
addresses of the next nodes. The final link is the null pointer. -/
def chain (γ : GName) : List Node → Assertion
  | [] => iprop(emp)
  | n::xs => iprop(tickets γ (node n (top xs)) ∗ chain γ xs)

def representation (γ : GName) (s : Site) (xs : List Node) :=
  iprop(tickets γ (container s (top xs)) ∗ chain γ xs)

variable {s t : Site} {a : Addr} {n : Node} {xs ys : List Node} {γ : GName}
  {k : Key} {j : Nat}

theorem chain.tickets_iff : chain γ xs ⊣⊢ tickets γ (nodes xs) := by
  induction xs with
  | nil => simp only [chain,nodes,tickets]; constructor <;> iintro H <;> iexact H
  | cons n xs ih =>
    rw [chain,nodes]
    constructor
    · iintro ⟨N,C⟩
      ihave H := ih.1 $$ C
      iapply (tickets.append _ _).2 $$ [$N $H]
    · iintro T
      ihave ⟨N,H⟩ := (tickets.append _ _).1 $$ T
      ihave C := ih.2 $$ H
      iframe

theorem representation.tickets_iff :
    representation γ s xs ⊣⊢ tickets γ (resources s xs) := by
  unfold representation resources
  constructor
  · iintro ⟨N,C⟩
    ihave H := chain.tickets_iff.1 $$ C
    iapply (tickets.append _ _).2 $$ [$N $H]
  · iintro T
    ihave ⟨N,H⟩ := (tickets.append _ _).1 $$ T
    ihave C := chain.tickets_iff.2 $$ H
    iframe

theorem container.unique (s : Site) (a : Addr) : ((container s a).map Prod.fst).Nodup := by
  simp [container,ownerKey,cellKey,Site.field]

theorem node.unique (n : Node) (a : Addr) : ((node n a).map Prod.fst).Nodup := by
  simp [node,ownerKey,cellKey,Node.data,Node.next]

theorem container.owner_mem : ownerKey j ∈ (container s a).map Prod.fst ↔ s.owns j := by
  simp [container,ownerKey,cellKey,Site.field,Site.owns]
  omega

theorem node.owner_mem : ownerKey j ∈ (node n a).map Prod.fst ↔ n.owns j := by
  simp [node,ownerKey,cellKey,Node.data,Node.next,Node.owns]
  omega

theorem nodes.owner_mem : ownerKey j ∈ (nodes xs).map Prod.fst ↔ inside xs j := by
  induction xs with
  | nil => simp [nodes]
  | cons n xs ih => simp only [nodes,List.map_append,List.mem_append,node.owner_mem,ih,inside_cons]

theorem resources.owner_mem : ownerKey j ∈ (resources s xs).map Prod.fst ↔ footprint s xs j := by
  simp only [resources,List.map_append,List.mem_append,container.owner_mem,nodes.owner_mem,footprint]

theorem container.member (h : k ∈ (container s a).map Prod.fst) : s.owns k.1 := by
  simp only [container,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp [Site.owns,ownerKey,cellKey,Site.field]

theorem node.member (h : k ∈ (node n a).map Prod.fst) : n.owns k.1 := by
  simp only [node,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Node.owns,ownerKey,cellKey,Node.data,Node.next]

theorem nodes.member (h : k ∈ (nodes xs).map Prod.fst) : inside xs k.1 := by
  induction xs with
  | nil => contradiction
  | cons n xs ih =>
    rw [nodes,List.map_append,List.mem_append] at h
    exact inside_cons.mpr (h.imp node.member ih)

theorem resources.member (h : k ∈ (resources s xs).map Prod.fst) : footprint s xs k.1 := by
  rw [resources,List.map_append,List.mem_append] at h
  exact h.imp container.member nodes.member

theorem nodes.unique : ((nodes xs).map Prod.fst).Nodup ↔ separated xs := by
  induction xs with
  | nil => simp [nodes,separated]
  | cons n xs ih =>
    rw [nodes,List.map_append,List.nodup_append,separated_cons,ih]
    constructor
    · rintro ⟨_,sep,d⟩
      exact ⟨fun _ hj hk => d _ (node.owner_mem.mpr hj) _ (nodes.owner_mem.mpr hk) rfl,sep⟩
    · rintro ⟨d,sep⟩
      exact ⟨node.unique _ _,sep,fun k h j g eq =>
        d k.1 (node.member h) (nodes.member (eq ▸ g))⟩

theorem resources.unique : ((resources s xs).map Prod.fst).Nodup ↔
    separated xs ∧ ∀ j, s.owns j → ¬inside xs j := by
  rw [resources,List.map_append,List.nodup_append,nodes.unique]
  constructor
  · rintro ⟨_,sep,d⟩
    exact ⟨sep,fun _ hj hk => d _ (container.owner_mem.mpr hj) _ (nodes.owner_mem.mpr hk) rfl⟩
  · rintro ⟨sep,d⟩
    exact ⟨container.unique _ _,sep,fun k h j g eq =>
      d k.1 (container.member h) (nodes.member (eq ▸ g))⟩

theorem representation.disjoint :
    representation γ s xs ∗ representation γ t ys ⊢
      ⌜∀ j, footprint s xs j → ¬footprint t ys j⌝ := by
  iintro ⟨S,T⟩
  ihave S := representation.tickets_iff.1 $$ S
  ihave T := representation.tickets_iff.1 $$ T
  ihave %d := tickets.disjoint $$ [$S $T]
  ipureintro
  exact fun _ h g => d _ (resources.owner_mem.mpr h) (resources.owner_mem.mpr g)

end Theseus.Library.IntList
