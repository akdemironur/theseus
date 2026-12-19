import Theseus.Library.IntList.Layout

/-! A path follows the imported next member in memory. Its length is the
number of links traversed. Null is a possible endpoint, never a source. -/
namespace Theseus.Library.IntList

def Edge (m : Memory) (a b : Addr) : Prop :=
  a ≠ .null ∧ ∃ d, m.member (.loc a) "d3" = .ok (.loc d) ∧ m.load (.loc d) = .ok (.ptr b)

inductive Path (m : Memory) : Nat → Addr → Addr → Prop
  | refl : Path m 0 a a
  | step : Edge m a b → Path m k b c → Path m (k+1) a c

def reaches (m : Memory) (a b : Addr) : Prop := b ≠ .null ∧ ∃ k, Path m k a b

variable {m : Memory} {n : Node} {xs : List Node} {a b c : Addr} {k : Nat}

theorem NodeAt.nonnull (h : NodeAt m n b) : n.loc ≠ .null := by
  intro eq
  exact h.nz (congrArg Addr.block eq)

theorem NodeAt.element (h : NodeAt m n b) : m.element n.loc = .ok n.header := by
  simp [Memory.element,Memory.storageAt,Node.loc,h.nz,h.header,Node.header]

theorem NodeAt.recordAt (h : NodeAt m n b) : m.recordAt n.loc = .ok (n.loc,n.header) := by
  simp only [Memory.recordAt,h.element]
  rfl

theorem NodeAt.link (h : NodeAt m n b) :
    m.member (.loc n.loc) "d3" = .ok (.loc n.next) := by
  simp only [Memory.member,h.recordAt]
  rfl

theorem NodeAt.edge (h : NodeAt m n b) : Edge m n.loc b :=
  ⟨h.nonnull,_,h.link,h.next.load (by intro eq; cases eq)⟩

theorem Edge.unique (h : Edge m a b) (g : Edge m a c) : b = c := by
  obtain ⟨_,d,member,read⟩ := h
  obtain ⟨_,e,member',read'⟩ := g
  rw [member] at member'
  cases member'
  rw [read] at read'
  cases read'
  rfl

theorem Chain.finite (h : Chain m xs) (p : Path m k (top xs) b) : k ≤ xs.length := by
  induction h generalizing k with
  | nil =>
    cases p with
    | refl => exact Nat.le_refl _
    | step edge _ => exact (edge.1 rfl).elim
  | cons node _ ih =>
    cases p with
    | refl => exact Nat.zero_le _
    | step edge tail =>
      rw [edge.unique node.edge] at tail
      exact Nat.succ_le_succ (ih tail)

theorem Chain.to_null (h : Chain m xs) : Path m xs.length (top xs) .null := by
  induction h with
  | nil => exact .refl
  | cons node _ ih => exact .step node.edge ih

theorem Chain.reachable (h : Chain m xs) :
    reaches m (top xs) b ↔ ∃ n ∈ xs, n.loc = b := by
  induction h with
  | nil =>
    constructor
    · rintro ⟨nz,k,p⟩
      cases p with
      | refl => exact (nz rfl).elim
      | step edge _ => exact (edge.1 rfl).elim
    · simp
  | @cons n xs node tail ih =>
    constructor
    · rintro ⟨nz,k,p⟩
      cases p with
      | refl => exact ⟨n,.head _,rfl⟩
      | step edge rest =>
        rw [edge.unique node.edge] at rest
        obtain ⟨x,hx,eq⟩ := ih.mp ⟨nz,_,rest⟩
        exact ⟨x,.tail _ hx,eq⟩
    · rintro ⟨x,hx,eq⟩
      cases hx with
      | head => subst b; exact ⟨node.nonnull,0,.refl⟩
      | tail _ mem =>
        obtain ⟨nz,k,p⟩ := ih.mpr ⟨x,mem,eq⟩
        exact ⟨nz,k+1,.step node.edge p⟩

theorem Chain.no_cycle (h : Chain m xs) (sep : separated xs) (mem : n ∈ xs) :
    ¬ Path m (k+1) n.loc n.loc := by
  induction h with
  | nil => contradiction
  | @cons x xs node tail ih =>
    obtain ⟨outside,rest⟩ := separated_cons.mp sep
    cases mem with
    | head =>
      intro p
      cases p with
      | step edge walk =>
        rw [edge.unique node.edge] at walk
        obtain ⟨b,hb,eq⟩ := tail.reachable.mp ⟨node.nonnull,k,walk⟩
        have eq' : b.root = n.root := congrArg Addr.block eq
        exact outside n.root ⟨Nat.le_refl _,by omega⟩ ⟨b,hb,by unfold Node.owns; omega⟩
    | tail _ mem => exact ih rest mem

theorem Chain.acyclic (h : Chain m xs) (sep : separated xs) (reach : reaches m (top xs) a) :
    ¬ Path m (k+1) a a := by
  obtain ⟨n,mem,rfl⟩ := h.reachable.mp reach
  exact h.no_cycle sep mem

theorem Ready.reachable {s : Site} (h : Ready m s xs) :
    reaches m (top xs) a ↔ ∃ n ∈ xs, n.loc = a := h.chain.reachable

theorem Ready.acyclic {s : Site} (h : Ready m s xs) (reach : reaches m (top xs) a) :
    ¬ Path m (k+1) a a := h.chain.acyclic h.sep reach

theorem Ready.distinct_nodes {s : Site} (h : Ready m s xs) :
    (xs.map Node.root).Nodup := h.sep.nodup

end Theseus.Library.IntList
