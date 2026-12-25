import Theseus.Framework.Structural

/-! One backing block, divided into an initialized prefix and a live
indeterminate tail. Neither splitting nor taking the empty prefix splits
the allocation authority. -/
noncomputable section
namespace Theseus.Framework.Structural
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure ArraySite where
  (key generation : Nat)
  storage : Storage
  extent : Nat

namespace ArraySite

def base (a : ArraySite) : Addr := ⟨a.key,0⟩

private def accepts (a : ArraySite) (b : Block) :=
  b.storage = a.storage ∧ b.ty = some .int ∧ b.size = a.extent ∧
  b.generation = a.generation ∧ b.phase = .live ∧ b.elements = none ∧ b.scalarPrefix = none

def backing (a : ArraySite) (check : Prop) (body : GName → Assertion) : Shape :=
  .require (a.key ≠ 0 ∧ check)
    (.block a.key a.accepts (fun γ => iprop(owner γ a.key a.storage .int a.extent ∗ body γ)))

def interval (a : ArraySite) : Description (List Int) := fun xs =>
  a.backing (a.extent = xs.length) (fun γ => slice γ a.base a.generation xs)

def initialized (a : ArraySite) (xs : List Int) (free : Nat) : Shape :=
  a.backing (a.extent = xs.length + free) (fun γ =>
    region γ a.base a.generation .int (xs.map Value.num ++ List.replicate free .uninit))

variable {a : ArraySite} {xs ys : List Int} {m : Memory} {b : Block} {free : Nat}
  {γ : GName} {body : GName → Assertion} {check : Prop}

theorem physical (valid : (a.backing check body).Valid m) (rt : m.constantFloor = none) :
    check ∧ Range m a.base a.extent ∧
    ∃ b, Allocation m a.key b a.storage .int a.extent ∧ b.generation = a.generation ∧
      b.phase = .live := by
  obtain ⟨⟨nz,fact⟩,v,found,kind,ty,size,gen,phase,elements,_⟩ := valid
  refine ⟨fact,⟨nz,⟨v,found,ty,elements,?_⟩,rt⟩,v,⟨nz,found,kind,ty,size⟩,gen,phase⟩
  simp [base,size]

theorem empty : (a.interval []).issued γ ⊣⊢ owner γ a.key a.storage .int a.extent := by
  simp only [interval,backing,Shape.issued,slice.empty]
  constructor
  · iintro ⟨O,-⟩; iexact O
  · iintro O; iframe

theorem divide : (a.interval (xs ++ ys)).issued γ ⊣⊢
    owner γ a.key a.storage .int a.extent ∗ slice γ a.base a.generation xs ∗
    slice γ (advance a.base xs.length) a.generation ys := by
  simp only [interval,backing,Shape.issued]
  constructor
  · iintro ⟨O,T⟩
    iframe O
    iapply slice.split xs ys $$ T
  · iintro ⟨O,X,Y⟩
    iframe O
    iapply slice.join xs ys $$ [$X $Y]

private theorem expose : (a.initialized xs free).issued γ ⊣⊢
    owner γ a.key a.storage .int a.extent ∗ slice γ a.base a.generation xs ∗
      region γ (advance a.base xs.length) a.generation .int (List.replicate free .uninit) := by
  simp only [initialized,backing,Shape.issued]
  constructor
  · iintro ⟨O,T⟩
    iframe O
    have eq := region.split (γ := γ) (a := a.base) (t := .int) (g := a.generation)
      (xs.map Value.num) (List.replicate free .uninit)
    rw [region.numbers,List.length_map] at eq
    iapply eq $$ T
  · iintro ⟨O,X,Y⟩
    iframe O
    have eq := region.join (γ := γ) (a := a.base) (t := .int) (g := a.generation)
      (xs.map Value.num) (List.replicate free .uninit)
    rw [region.numbers,List.length_map] at eq
    iapply eq $$ [$X $Y]

theorem full : a.initialized xs 0 = a.interval xs := by
  simp only [initialized,List.replicate_zero,List.append_nil,region.numbers,interval,Nat.add_zero]

theorem extend (atEnd : Slot m (advance a.base xs.length) b a.generation .int .live .uninit)
    (x : Int) : heap γ m ∗ (a.initialized xs (free+1)).issued γ ⊢ |==>
    (heap γ (put m (advance a.base xs.length) b (.num x)) ∗
      (a.initialized (xs ++ [x]) free).issued γ) := by
  iintro ⟨W,T⟩
  have old := (expose (γ := γ) (a := a) (xs := xs) (free := free+1)).1
  rw [List.replicate_succ,region] at old
  ihave ⟨O,X,U,F⟩ := old $$ T
  imod Indexed.write (w := .num x) atEnd trivial $$ [$W $U] with ⟨W,Y⟩
  imodintro
  iframe W
  have new := (expose (γ := γ) (a := a) (xs := xs ++ [x]) (free := free)).2
  rw [List.length_append,List.length_singleton,← advance_add] at new
  iapply new
  iframe O F
  iapply slice.join xs [x]
  iframe X
  iapply slice.singleton.2 $$ Y

theorem extendValid (valid : (a.initialized xs (free+1)).Valid m)
    (atEnd : Slot m (advance a.base xs.length) b a.generation .int .live .uninit)
    (x : Int) : (a.initialized (xs ++ [x]) free).Valid
      (put m (advance a.base xs.length) b (.num x)) := by
  obtain ⟨⟨nz,size⟩,v,hv,ok⟩ := valid
  have slot : m.blocks[a.key]? = some (some b) := atEnd.present
  have same : v = b := Option.some.inj (Option.some.inj (hv.symm.trans slot))
  subst v
  refine ⟨⟨nz,by simp only [List.length_append,List.length_singleton]; omega⟩,
    {b with cells := b.cells.insert xs.length (.num x)},?_,?_⟩
  · simp [put,advance,base,(Array.getElem?_eq_some_iff.mp slot).choose]
  · exact ok

theorem noDouble {x y : Shape} (hx : a.key ∈ x.support) (hy : a.key ∈ y.support) :
    ¬ (x.product y).Valid m := fun h => Shape.separated h hx hy

end ArraySite
end Theseus.Framework.Structural
