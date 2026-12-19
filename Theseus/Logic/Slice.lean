import Theseus.Logic.IndexedRules

/-! A contiguous borrow holds one exclusive permission per element.
Pointer arithmetic also needs an allocated range, including for empty
slices. The caller can frame the separate allocation ticket. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

def advance (a : Addr) (i : Nat) : Addr := ⟨a.block,a.index+i⟩

@[simp] theorem advance_zero (a : Addr) : advance a 0 = a := rfl

@[simp] theorem advance_add (a : Addr) (i j : Nat) :
    advance (advance a i) j = advance a (i+j) := by simp [advance,Nat.add_assoc]

structure Range (m : Memory) (a : Addr) (n : Nat) : Prop where
  nz : a.block ≠ 0
  allocated : ∃ b, m.blocks[a.block]? = some (some b) ∧ b.ty = some .int ∧
    b.elements = none ∧ a.index + n ≤ b.size
  runtime : m.constantFloor = none

/-- One permission per live scalar object, including indeterminate objects.
The allocation kind and full extent are held by the separate owner. -/
def region (γ : GName) (a : Addr) (g : Nat) (t : Ty) : List Value → Assertion
  | [] => iprop(emp)
  | v :: vs => iprop(cell γ a g t .live v ∗ region γ (advance a 1) g t vs)

def slice (γ : GName) (a : Addr) (g : Nat) : List Int → Assertion
  | [] => iprop(emp)
  | x :: xs => iprop(integer γ a g x ∗ slice γ (advance a 1) g xs)

variable {γ : GName} {a d : Addr} {g g' i j n : Nat} {m out : Memory}
  {b : Block} {xs ys : List Int} {x y : Int}

theorem Range.sub (r : Range m a n) (h : i+j ≤ n) : Range m (advance a i) j := by
  obtain ⟨b,hb,ty,el,le⟩ := r.allocated
  exact ⟨r.nz,⟨b,hb,ty,el,by simp [advance]; omega⟩,r.runtime⟩

theorem Range.offset (r : Range m a n) (le : i ≤ n) :
    m.offset (.ptr a) i = .ok (.ptr (advance a i)) := by
  obtain ⟨b,hb,_,_,bound⟩ := r.allocated
  have nz : (a == Addr.null) = false := by
    change (a.block == 0 && a.index == 0) = false
    simp [r.nz]
  have hi : ¬(a.index : Int) + i > b.size := by omega
  simp [Memory.offset,Memory.storageAt,r.nz,hb,nz,Bind.bind,Except.bind,hi,
    show ¬(a.index : Int) + i < 0 by omega,advance]
  rfl

theorem Range.one_past (r : Range m a n) :
    m.offset (.ptr a) n = .ok (.ptr (advance a n)) := r.offset (Nat.le_refl _)

/-- At the end of a whole allocation even a glvalue load fails. A
subrange end may instead be the first cell of a different borrow. -/
theorem past_end (nz : a.block ≠ 0) (hb : m.blocks[a.block]? = some (some b))
    (endOfBlock : a.index + n = b.size) :
    m.load (.loc (advance a n)) = .error (.ub "out-of-bounds access") := by
  simp [Memory.load,Memory.element,Memory.storageAt,advance,nz,hb,endOfBlock]

namespace region
variable {vs : List Value} {t : Ty} {x : Value}

theorem split (vs ys : List Value) :
    region γ a g t (vs ++ ys) ⊢ region γ a g t vs ∗ region γ (advance a vs.length) g t ys := by
  induction vs generalizing a with
  | nil =>
    simp only [region,List.nil_append,List.length_nil,advance_zero]
    iintro H; iframe
  | cons x vs ih =>
    simp only [List.cons_append,region,List.length_cons]
    iintro ⟨X,H⟩
    have tail := ih (a := advance a 1)
    rw [advance_add,Nat.add_comm 1] at tail
    ihave ⟨L,R⟩ := tail $$ H
    iframe

theorem join (vs ys : List Value) :
    region γ a g t vs ∗ region γ (advance a vs.length) g t ys ⊢ region γ a g t (vs ++ ys) := by
  induction vs generalizing a with
  | nil =>
    simp only [region,List.nil_append,List.length_nil,advance_zero]
    iintro ⟨-,Y⟩; iexact Y
  | cons x vs ih =>
    simp only [List.cons_append,region,List.length_cons]
    iintro ⟨⟨X,H⟩,R⟩
    have tail := ih (a := advance a 1)
    rw [advance_add,Nat.add_comm 1] at tail
    iframe X
    iapply tail $$ [$H $R]

theorem focus (atIndex : vs[i]? = some x) :
    region γ a g t vs ⊢ cell γ (advance a i) g t .live x ∗
      ∀ y : Value, cell γ (advance a i) g t .live y -∗ region γ a g t (vs.set i y) := by
  induction vs generalizing i a with
  | nil => simp at atIndex
  | cons z vs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atIndex
      subst z
      simp only [region,advance_zero,List.set_cons_zero]
      iintro ⟨X,H⟩
      iframe X
      iintro %w Y
      iframe
    | succ i =>
      have tail := ih (a := advance a 1) (i := i) atIndex
      rw [advance_add,Nat.add_comm 1] at tail
      simp only [region,List.set_cons_succ]
      iintro ⟨Z,H⟩
      ihave ⟨X,K⟩ := tail $$ H
      iframe X
      iintro %w Y
      iframe Z
      iapply K $$ %w Y

theorem numbers (ys : List Int) :
    region γ a g .int (ys.map Value.num) = slice γ a g ys := by
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,region,slice,ih]

end region

namespace slice

theorem empty : slice γ a g [] = iprop(emp) := rfl

theorem singleton : slice γ a g [x] ⊣⊢ integer γ a g x := by
  simp only [slice]
  constructor
  · iintro ⟨X,-⟩; iexact X
  · iintro X; iframe

theorem split (xs ys : List Int) :
    slice γ a g (xs ++ ys) ⊢ slice γ a g xs ∗ slice γ (advance a xs.length) g ys := by
  simpa only [← List.map_append,region.numbers,List.length_map] using
    region.split (γ := γ) (a := a) (g := g) (t := .int) (xs.map Value.num) (ys.map Value.num)

theorem join (xs ys : List Int) :
    slice γ a g xs ∗ slice γ (advance a xs.length) g ys ⊢ slice γ a g (xs ++ ys) := by
  simpa only [← List.map_append,region.numbers,List.length_map] using
    region.join (γ := γ) (a := a) (g := g) (t := .int) (xs.map Value.num) (ys.map Value.num)

theorem focus (atIndex : xs[i]? = some x) :
    slice γ a g xs ⊢ integer γ (advance a i) g x ∗
      ∀ y : Int, integer γ (advance a i) g y -∗ slice γ a g (xs.set i y) := by
  have h : (xs.map Value.num)[i]? = some (.num x) := by simp [atIndex]
  rw [← region.numbers]
  unfold integer
  iintro X
  ihave ⟨Y,K⟩ := region.focus h $$ X
  iframe Y
  iintro %y Z
  rw [← region.numbers,List.map_set]
  iapply K $$ %(Value.num y) Z

theorem lookup (atIndex : xs[i]? = some x) :
    heap γ m ∗ slice γ a g xs ⊢
      ⌜∃ b, Slot m (advance a i) b g .int .live (.num x)⌝ := by
  iintro ⟨W,H⟩
  ihave ⟨X,-⟩ := focus atIndex $$ H
  iapply agreement $$ [$W $X]

theorem disjoint (hi : i < xs.length) (hj : j < ys.length) :
    slice γ a g xs ∗ slice γ d g' ys ⊢ ⌜advance a i ≠ advance d j⌝ := by
  by_cases eq : advance a i = advance d j
  · have left := focus (γ := γ) (a := a) (g := g) (List.getElem?_eq_getElem hi)
    rw [eq] at left
    iintro ⟨L,R⟩
    ihave ⟨X,-⟩ := left $$ L
    ihave ⟨Y,-⟩ := focus (List.getElem?_eq_getElem hj) $$ R
    unfold integer
    ihave %absurd := Indexed.exclusive $$ [$X $Y]
    contradiction
  · iintro _; ipureintro; exact eq

theorem update (atIndex : xs[i]? = some x)
    (h : Slot m (advance a i) b g .int .live (.num x)) (y : Int) :
    heap γ m ∗ slice γ a g xs ⊢ |==>
      (heap γ (put m (advance a i) b (.num y)) ∗ slice γ a g (xs.set i y)) := by
  iintro ⟨W,H⟩
  ihave ⟨X,K⟩ := focus atIndex $$ H
  unfold integer
  imod write (w := .num y) h trivial $$ [$W $X] with ⟨W,X⟩
  imodintro
  iframe W
  iapply K $$ %y X

end slice
end Theseus.Logic.Indexed
