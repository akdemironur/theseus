import Theseus.Framework.Structural
import Theseus.Framework.Segments

/-! Compile a node description to the same structural language as
a nonrecursive record. The successor is fixed before interpreting each
node and the remaining model decreases at every recursive call. -/
noncomputable section
namespace Theseus.Framework.Structural
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Nodes {α : Type} (d : Segments.Shape α) where
  member : Description (α × Addr)
  layout : Memory → α → Prop
  blocks : ∀ x a j, j ∈ (member (x,a)).support ↔ d.owns x j
  valid : ∀ m x a, (member (x,a)).Valid m ↔ layout m x
  permission : ∀ γ x a, (member (x,a)).issued γ = tickets γ (d.issue x a)

namespace Nodes
variable {α : Type} {d : Segments.Shape α} (N : Nodes d)
  {m : Memory} {xs ys : List α} {j : Nat} {a b c : Addr} {γ : GName}

def chain (b : Addr) : Description (List α)
  | [] => .unit
  | x::xs => .product (N.member (x,d.front xs b)) (chain b xs)

private theorem support : j ∈ (N.chain b xs).support ↔ d.inside xs j := by
  induction xs with
  | nil => simp [chain,Shape.support,Segments.Shape.inside]
  | cons x xs ih =>
    rw [chain,Shape.support,List.mem_append,N.blocks,ih,Segments.Shape.inside_cons]

theorem materialize : (N.chain b xs).issued γ = d.path γ xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [chain,Shape.issued,N.permission,ih,Segments.Shape.path]

theorem admissible : (N.chain b xs).Valid m ↔
    (∀ x ∈ xs, N.layout m x) ∧ d.separate xs := by
  induction xs with
  | nil => simp [chain,Shape.Valid,Segments.Shape.separate]
  | cons x xs ih =>
    rw [chain,Shape.Valid,N.valid,ih,Segments.Shape.separate,Segments.Shape.separate,List.pairwise_cons]
    constructor
    · rintro ⟨h,⟨tail,sep⟩,dis⟩
      refine ⟨List.forall_mem_cons.mpr ⟨h,tail⟩,?_,sep⟩
      exact fun y hy k left right => dis k ((N.blocks ..).mpr left) (N.support.mpr ⟨y,hy,right⟩)
    · rintro ⟨all,apart,sep⟩
      obtain ⟨h,tail⟩ := List.forall_mem_cons.mp all
      refine ⟨h,⟨tail,sep⟩,?_⟩
      intro k left right
      obtain ⟨y,hy,own⟩ := N.support.mp right
      exact apart y hy k ((N.blocks ..).mp left) own

def segment (a b : Addr) (xs : List α) : Shape :=
  .require (a = d.front xs b ∧ d.clear xs b) (N.chain b xs)

theorem checked (valid : (N.segment a b xs).Valid m) :
    (N.segment a b xs).issued γ ⊣⊢ d.segment γ a xs b := by
  rw [segment,Shape.issued,N.materialize,Segments.Shape.segment]
  constructor
  · iintro H; iframe H; ipureintro; exact valid.1
  · iintro ⟨-,H⟩; iexact H

/-- The raw layout is independent of field values. Permission to join
still demands the actual link to the tail and endpoint exclusion. -/
theorem compatible :
    (N.segment a c (xs ++ ys)).Valid m ↔
      (N.segment a (d.front ys c) xs).Valid m ∧
      (N.segment (d.front ys c) c ys).Valid m ∧ d.apart xs ys ∧ d.clear xs c := by
  have sep : d.separate (xs ++ ys) ↔ d.separate xs ∧ d.separate ys ∧ d.apart xs ys := by
    rw [Segments.Shape.separate,List.pairwise_append]
    constructor
    · rintro ⟨l,r,check⟩
      refine ⟨l,r,?_⟩
      rintro k ⟨x,hx,xk⟩ ⟨y,hy,yk⟩
      exact check x hx y hy k xk yk
    · rintro ⟨l,r,check⟩
      exact ⟨l,r,fun x hx y hy k xk yk => check k ⟨x,hx,xk⟩ ⟨y,hy,yk⟩⟩
  simp only [segment,Shape.Valid,N.admissible,Segments.Shape.front_append,
    Segments.Shape.clear_append,List.forall_mem_append,sep]
  constructor
  · rintro ⟨⟨start,left,right⟩,⟨ok1,ok2⟩,s1,s2,apart⟩
    refine ⟨⟨⟨start,?_⟩,ok1,s1⟩,⟨⟨trivial,right⟩,ok2,s2⟩,apart,left⟩
    cases ys with
    | nil => exact left
    | cons x ys =>
      exact .inr fun bad => apart _ bad ⟨x,.head _,d.root x⟩
  · rintro ⟨⟨⟨start,_⟩,ok1,s1⟩,⟨⟨_,right⟩,ok2,s2⟩,apart,left⟩
    exact ⟨⟨start,left,right⟩,⟨ok1,ok2⟩,s1,s2,apart⟩

end Nodes
end Theseus.Framework.Structural
