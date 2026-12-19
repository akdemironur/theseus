import Theseus.Library.IntList.Public

/-! Node identities distinguish equal payloads. Each receiver owns a
scalar pointer after its root. Each node owns two scalar members. -/
namespace Theseus.Library.IntList

def ptrTy := Ty.ptr nodeTy

def Site.field (s : Site) : Addr := ⟨s.root+1,0⟩
def Site.owns (s : Site) (j : Nat) : Prop := s.root ≤ j ∧ j ≤ s.root+1

structure Node where
  root : Nat
  value : Int
  deriving Repr, DecidableEq

def Node.loc (n : Node) : Addr := ⟨n.root,0⟩
def Node.data (n : Node) : Addr := ⟨n.root+1,0⟩
def Node.next (n : Node) : Addr := ⟨n.root+2,0⟩
def Node.owns (n : Node) (j : Nat) : Prop := n.root ≤ j ∧ j ≤ n.root+2

def top : List Node → Addr
  | [] => .null
  | n :: _ => n.loc

def inside (xs : List Node) (j : Nat) : Prop := ∃ n ∈ xs, n.owns j
def footprint (s : Site) (xs : List Node) (j : Nat) := s.owns j ∨ inside xs j
def apart (xs ys : List Node) : Prop := ∀ j, inside xs j → ¬inside ys j

/-- Distinct allocations and distinct subobjects, including member blocks. -/
def separated (xs : List Node) : Prop :=
  xs.Pairwise (fun a b => ∀ j, a.owns j → ¬b.owns j)

variable {xs ys : List Node} {a b : Node} {j : Nat}

@[simp] theorem inside_nil : ¬inside [] j := by simp [inside]
@[simp] theorem inside_cons : inside (a::xs) j ↔ a.owns j ∨ inside xs j := by
  simp [inside]

@[simp] theorem inside_reverse : inside xs.reverse j ↔ inside xs j := by
  simp [inside]

@[simp] theorem inside_append : inside (xs ++ ys) j ↔ inside xs j ∨ inside ys j := by
  simp [inside,or_and_right,exists_or]

theorem apart.symm (h : apart xs ys) : apart ys xs := fun j b a => h j a b

theorem separated_cons : separated (a::xs) ↔ (∀ j, a.owns j → ¬inside xs j) ∧ separated xs := by
  simp only [separated,List.pairwise_cons]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro h j ha ⟨n,mem,hn⟩
    exact h n mem j ha hn
  · intro h n mem j ha hn
    exact h j ha ⟨n,mem,hn⟩

theorem separated.reverse (h : separated xs) : separated xs.reverse := by
  unfold separated
  exact List.pairwise_reverse.mpr (List.Pairwise.imp (fun h j hb ha => h j ha hb) h)

theorem separated.nodup (h : separated xs) : (xs.map Node.root).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨disjoint,sep⟩ := separated_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih sep⟩
    rintro mem
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp mem
    exact disjoint a.root ⟨Nat.le_refl _,by omega⟩ ⟨n,hn,by unfold Node.owns; omega⟩

theorem separated.join (h : separated xs) (g : separated ys) (d : apart xs ys) :
    separated (xs ++ ys) := by
  apply List.pairwise_append.mpr
  exact ⟨h,g,fun a ha b hb j hj hk => d j ⟨a,ha,hj⟩ ⟨b,hb,hk⟩⟩

theorem reverse_identity (xs : List Node) :
    xs.reverse.map Node.root = (xs.map Node.root).reverse ∧
    xs.reverse.map Node.value = (xs.map Node.value).reverse :=
  ⟨List.map_reverse,List.map_reverse⟩

theorem reverse_progress (n : Node) (todo done : List Node) :
    (n::todo).reverse ++ done = todo.reverse ++ n::done := by simp

end Theseus.Library.IntList
