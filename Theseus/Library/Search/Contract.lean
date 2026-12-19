import Theseus.Library.Search.Window
import Theseus.Library.Search.Cost
import Theseus.Logic.TemplateInvocation
import Theseus.Logic.ObservedInvocation

/-! Both representations implement one first-match specification.
A caller loans only the searched values. Earlier and later positions
remain available for framing, even on an empty search. -/
noncomputable section
namespace Theseus.Library.Search
open Logic Logic.Indexed Logic.Iter Iris Iris.BI
local bi (IProp CppGF)

variable {d : Template} {p : Program} {w : Window d} {m : Memory} {γ : GName}
  {k : Code} {vs : Stack} {i : Info} {a b : Expr} {mode : Mode} {j : Nat}
  {xs left right : List Int}

def values (γ : GName) (w : Window d) (j : Nat) (xs : List Int) :=
  borrow γ (w.pos j) (xs.map Value.num)

def result (w : Window d) (xs : List Int) := w.first + seek w.key xs

structure Spec (p : Program) (d : Template) : Prop where
  search : ∀ {γ m k vs} (w : Window d) (mode : Mode) (xs : List Int), Inputs w m →
    w.first + xs.length = w.last → Object.Ordinary k →
    m.blocks.size + mode.room xs.length ≤ 2^31 →
    Invocation γ p (d.fn mode) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (mode.slots w.key xs) (.num (result w xs)) [] (values γ w w.first xs))

theorem values.split :
    values γ w j (left ++ xs) ⊢ values γ w j left ∗ values γ w (j+left.length) xs := by
  unfold values
  rw [List.map_append]
  have split := borrow.split γ (w.pos j) (left.map Value.num) (xs.map Value.num)
  rw [List.length_map] at split
  exact split

theorem values.join :
    values γ w j left ∗ values γ w (j+left.length) xs ⊢ values γ w j (left ++ xs) := by
  unfold values
  rw [List.map_append]
  have join := borrow.join γ (w.pos j) (left.map Value.num) (xs.map Value.num)
  rw [List.length_map] at join
  exact join

theorem Spec.call (spec : Spec p d) (inputs : Inputs w m)
    (length : w.first + xs.length = w.last) (phase : Object.Ordinary k)
    (space : m.blocks.size + mode.room xs.length ≤ 2^31)
    (data : Eval p a m (.loc w.base) m) (range : Eval p b m (.loc w.range) m) :
    Rule γ p (.live (.eval (.specialization i (d.fn mode) [a,b]) :: k) vs m)
      m (values γ w w.first xs) k vs
      (retained m (mode.slots w.key xs) (.num (result w xs)) [] (values γ w w.first xs)) :=
  (spec.search w mode xs inputs length phase space).template2 data range

theorem Spec.framed (spec : Spec p d) (inputs : Inputs w m)
    (start : left.length = w.first) (length : w.first + xs.length = w.last)
    (phase : Object.Ordinary k) (space : m.blocks.size + mode.room xs.length ≤ 2^31)
    (data : Eval p a m (.loc w.base) m) (range : Eval p b m (.loc w.range) m) :
    Rule γ p (.live (.eval (.specialization i (d.fn mode) [a,b]) :: k) vs m)
      m (values γ w 0 (left ++ xs ++ right)) k vs
      (retained m (mode.slots w.key xs) (.num (result w xs)) []
        (values γ w 0 (left ++ xs ++ right))) := by
  let frame := iprop(values γ w 0 left ∗ values γ w w.last right)
  have l := values.split (γ := γ) (w := w) (j := 0) (left := left) (xs := xs)
  have r := values.split (γ := γ) (w := w) (j := 0) (left := left++xs) (xs := right)
  have L := values.join (γ := γ) (w := w) (j := 0) (left := left) (xs := xs)
  have R := values.join (γ := γ) (w := w) (j := 0) (left := left++xs) (xs := right)
  simp only [List.length_append,Nat.zero_add,start,length] at l r L R
  refine ((spec.call inputs length phase space data range).frame frame).consequence ?_ ?_
  · iintro A
    ihave ⟨B,Y⟩ := r $$ A
    ihave ⟨X,Items⟩ := l $$ B
    unfold frame
    iframe
  · intro e out word
    unfold retained frame
    iintro ⟨⟨H,Items⟩,X,Y⟩
    ihave B := L $$ [$X $Items]
    iframe H
    iapply R $$ [$B $Y]

end Theseus.Library.Search
