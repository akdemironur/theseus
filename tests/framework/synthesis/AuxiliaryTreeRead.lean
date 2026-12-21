import AuxiliaryTreeCells
import TreeBody
import Theseus.Framework.Projection

/-! Keep both actual source indices in the proof even when the two children
have the same link value. The second read follows the left push. -/
noncomputable section
namespace Theseus.Tests.TreeCells
open Framework Framework.Tree Framework.Buffer TreeInput
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def active := cpp_select% (Part.test TreeBody.scan.statement)
def step := cpp_select% (Part.statement TreeBody.scan.statement 0)
def condition := cpp_select% (Part.statement step 3)
def push := cpp_select% (Part.statement condition 0)
def firstRead := cpp_select% (Part.operand (cpp_select% (Part.expression
  (cpp_select% (Part.statement push 0)))) 1)
def secondRead := cpp_select% (Part.operand (cpp_select% (Part.expression
  (cpp_select% (Part.statement push 2)))) 1)

def data := cpp_select% (Part.formal TreeBody.selected.fn 0)
def size := cpp_select% (Part.formal TreeBody.selected.fn 1)
def depth := (cpp_select% (Part.binding (cpp_select%
  (Part.statement TreeBody.selected.fn.body 0)))).1
def count := (cpp_select% (Part.binding (cpp_select%
  (Part.statement TreeBody.selected.fn.body 1)))).1
def root := (cpp_select% (Part.binding (cpp_select%
  (Part.statement TreeBody.selected.fn.body 2)))).1

def frame (c : Input) (t : Shape) (k seen n : Nat) : Env :=
  [⟨root.id,4,.int,some (.num k),false⟩,⟨count.id,3,.int,some (.num seen),false⟩,
   ⟨depth.id,2,.int,some (.num n),false⟩] :: args data.id size.id c.base (entry t).length

def Access (p : Program) (c : Input) (ρ : Env) (ys : List Int)
    (e : Expr) (j : Nat) (value : Int) : Prop :=
  ∃ h i l r, e = .cast h "LValueToRValue" (.binary i "[]" l r) ∧
    Read p c ρ ys l (.ptr c.base) ∧ Read p c ρ ys r (.num j) ∧ ys[j]? = some value

variable {p : Program} {c : Input} {t : Shape} {seen : Nat} {tasks : List Task}

theorem Access.read {ρ : Env} {ys : List Int} {e : Expr} {j : Nat} {value : Int}
    (h : Access p c ρ ys e j value) : Read p c ρ ys e (.num value) := by
  obtain ⟨_,_,_,_,rfl,ptr,idx,hit⟩ := h
  exact Read.atIndex ptr idx rfl hit

structure Both (p : Program) (c : Input) (t : Shape) (seen : Nat) (l r : Shape)
    (k : Nat) (tasks : List Task) : Prop where
  first : Access p c ([]::[]::frame c t k seen tasks.length)
    (arena t tasks) firstRead k (left l k).link
  second : Access p c ([]::[]::frame c t k seen (tasks.length+1))
    (arena t (left l k::tasks)) secondRead (k+1) (right l r k).link

theorem loads {l r : Shape} {k : Nat} (h : Valid t seen (⟨.fork l r,k⟩::tasks)) :
    Both p c t seen l r k tasks := by
  obtain ⟨_,high⟩ := h.head.bound
  have limit := h.small
  unfold small at limit
  have fit : tasks.length < capacity t := h.fits
  have more : (left l k :: tasks).length < capacity t := h.visit.1.fits
  constructor
  · refine ⟨_,_,_,_,rfl,?_,?_,(h.head.read (stackSize (Nat.le_of_lt fit))).1⟩
    all_goals cpp_range_run
  · refine ⟨_,_,_,_,rfl,?_,?_,(h.head.read (stackSize (Nat.le_of_lt more))).2⟩
    · cpp_range_run
    · rw [Int.natCast_add,Int.natCast_one]
      cpp_range_run

theorem guard (c : Input) (t : Shape) (seen : Nat) (tasks : List Task) :
    Read p c (frame c t 0 seen tasks.length) (arena t tasks) active
      (boolean (decide (0 < tasks.length))) := by
  cpp_range_run

#print axioms loads
#print axioms Access.read
#print axioms guard
end Theseus.Tests.TreeCells
end
