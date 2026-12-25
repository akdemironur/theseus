import Std

/-! A finite ordered binary tree in a contiguous table. Each node owns
two adjacent cells. A positive integer is an offset from the beginning
of the arena, and zero denotes the empty tree. The first table offset
is the capacity of a separate scratch stack. -/
namespace Theseus.Framework.Tree

inductive Shape
  | empty
  | fork (left right : Shape)
  deriving Repr, DecidableEq

def Shape.count : Shape → Nat
  | .empty => 0
  | .fork l r => l.count + r.count + 1

def Shape.root (k : Nat) : Shape → Int
  | .empty => 0
  | .fork .. => k

def Shape.rows (k : Nat) : Shape → List Int
  | .empty => []
  | .fork l r =>
    l.root (k+2) :: r.root (k+2+2*l.count) ::
      (l.rows (k+2) ++ r.rows (k+2+2*l.count))

def Shape.addresses (k : Nat) : Shape → List Nat
  | .empty => []
  | .fork l r => k :: (l.addresses (k+2) ++ r.addresses (k+2+2*l.count))

def capacity (t : Shape) := t.count+1
def table (t : Shape) := t.rows (capacity t)
def entry (t : Shape) := (t.root (capacity t) :: List.replicate t.count 0) ++ table t
def result (t : Shape) := ((t.count : Int) :: List.replicate t.count 0) ++ table t
def small (t : Shape) := (entry t).length ≤ 2147483647

variable {k i j : Nat} {l r t : Shape}

@[simp] theorem rows_length (t : Shape) (k : Nat) : (t.rows k).length = 2*t.count := by
  induction t generalizing k with
  | empty => rfl
  | fork l r ih jh =>
    simp only [Shape.rows,Shape.count,List.length_cons,List.length_append,ih,jh]
    omega

theorem extent (t : Shape) : (entry t).length = 3*t.count+1 ∧
    (result t).length = (entry t).length := by
  simp [entry,result,table]
  omega

/-- No orphan table rows and no repeated node offsets. -/
private theorem enumeration (t : Shape) (k : Nat) :
    t.addresses k = List.range' k t.count 2 := by
  induction t generalizing k with
  | empty => rfl
  | fork l r ih jh =>
    rw [Shape.addresses,ih,jh,List.range'_append,Shape.count,List.range'_succ]

theorem unique (t : Shape) (k : Nat) : (t.addresses k).Nodup := by
  rw [enumeration]; exact List.nodup_range' 2

theorem apart (h : i ∈ t.addresses k) (g : j ∈ t.addresses k) (ne : i ≠ j) :
    i+2 ≤ j ∨ j+2 ≤ i := by
  rw [enumeration,List.mem_range'] at h g
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := g
  omega

theorem children (a : i ∈ l.addresses (k+2)) (b : j ∈ r.addresses (k+2+2*l.count)) :
    k+2 ≤ i ∧ i+2 ≤ j ∧ j+2 ≤ k+2+2*l.count+2*r.count := by
  rw [enumeration,List.mem_range'] at a b
  obtain ⟨_,_,rfl⟩ := a
  obtain ⟨_,_,rfl⟩ := b
  omega

/-- Every nonzero link descends to a strictly later row in a finite
table. A positive left and right child cannot designate the same row. -/
theorem forward (l r : Shape) (k : Nat) :
    (l.root (k+2) ≠ 0 → (k : Int) < l.root (k+2)) ∧
    (r.root (k+2+2*l.count) ≠ 0 → (k : Int) < r.root (k+2+2*l.count)) ∧
    (l.root (k+2) ≠ 0 → l.root (k+2) ≠ r.root (k+2+2*l.count)) := by
  cases l <;> cases r <;> simp only [Shape.root,Shape.count] <;> omega

structure Task where
  tree : Shape
  offset : Nat

def Task.link (a : Task) := a.tree.root a.offset
def left (l : Shape) (k : Nat) : Task := ⟨l,k+2⟩
def right (l r : Shape) (k : Nat) : Task := ⟨r,k+2+2*l.count⟩

/-- The exact subtree occupies a contiguous subrange of the immutable
table. Empty tasks may use a one-past offset. They never read a row. -/
def Located (t : Shape) (a : Task) : Prop :=
  ∃ before after, table t = before ++ (a.tree.rows a.offset ++ after) ∧
    a.offset = capacity t + before.length

theorem root_at (t : Shape) : Located t ⟨t,capacity t⟩ :=
  ⟨[],[],by simp [table],rfl⟩

theorem Located.descend (h : Located t ⟨.fork l r,k⟩) :
    Located t (left l k) ∧ Located t (right l r k) := by
  obtain ⟨before,after,eq,pos⟩ := h
  let head := before ++ [l.root (k+2),r.root (k+2+2*l.count)]
  constructor
  · refine ⟨head,r.rows (k+2+2*l.count) ++ after,?_,?_⟩
    · simp [eq,Shape.rows,left,head]
    · simp only [left,head,List.length_append,List.length_cons,List.length_nil]
      change k = _ at pos
      omega
  · refine ⟨head ++ l.rows (k+2),after,?_,?_⟩
    · simp [eq,Shape.rows,right,head]
    · simp only [right,head,List.length_append,List.length_cons,List.length_nil,rows_length]
      change k = _ at pos
      omega

theorem Located.bound (h : Located t ⟨.fork l r,k⟩) :
    capacity t ≤ k ∧ k+1 < (entry t).length := by
  obtain ⟨before,after,eq,pos⟩ := h
  change k = _ at pos
  have size := congrArg List.length eq
  simp only [table,List.length_append,rows_length,Shape.count] at size
  rw [(extent t).1]
  unfold capacity at pos ⊢
  omega

theorem Located.read (h : Located t ⟨.fork l r,k⟩)
    {stack : List Int} (fit : stack.length = capacity t) :
    (stack ++ table t)[k]? = some (left l k).link ∧
    (stack ++ table t)[k+1]? = some (right l r k).link := by
  obtain ⟨before,after,eq,pos⟩ := h
  change k = _ at pos
  rw [eq,← List.append_assoc]
  have len : (stack ++ before).length = k := by simp only [List.length_append,fit]; omega
  constructor
  · rw [List.getElem?_append_right (by omega),len,Nat.sub_self]; rfl
  · rw [List.getElem?_append_right (by omega),len,show k+1-k = 1 by omega]; rfl

end Theseus.Framework.Tree
