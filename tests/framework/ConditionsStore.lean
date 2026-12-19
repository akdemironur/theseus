import Theseus.Framework.VCMode
import Theseus.Framework.Projection
import Program
open Theseus Logic Logic.Indexed Framework

namespace Erase

def single := cpp_select% (definition program "_Z9clear_oneRi")
def selected := cpp_select% (single.position 0)
def argument := cpp_select% (Part.formal single.fn 0)

def update (a : Addr) (g : Nat) : VC.Effects Int where
  requires _ m := m.lookup argument.id = .ok (.loc a)
  own γ x _ := integer γ a g x
  permits _ y := y = 0
  normal _ _ e := e = .fall
  exceptional _ _ _ := False
  footprint _ m y out := m.write (.loc a) (.num y) = .ok out
  events _ _ w := w = []
  budget _ := 0
  charge _ _ := 0

set_option theseus.traceVC true in
theorem write (a : Addr) (g : Nat) : (update a g).statement selected := by
  cpp_vc_store
  cpp_vc_effect (0 : Int)
  cpp_report
  cpp_vc_auto
  · exact Slot.write (by assumption) _
  · simp [put,update]

open Iris Iris.BI
local bi (IProp CppGF)

/-- In the body of clear_one only the named argument can be written.
The address arrives existentially packaged with the caller's equality. -/
theorem clearReferent (γ : GName) (m : Memory) (a : Addr) (g : Nat) (z : Int)
    (F : Assertion) (localArg : m.lookup argument.id = .ok (.loc a)) :
    Statement γ program selected.statement m
      iprop((∃ b : Addr, ⌜b = a⌝ ∗ integer γ b g z) ∗ F)
      (fun e out w => iprop(F ∗ ⌜e = .fall ∧ m.write (.loc a) (.num 0) = .ok out ∧
        w = []⌝ ∗ integer γ a g 0)) := by
  cpp_step
  simp only [Int.zero_emod]
  cpp_spatial

def many := cpp_select% (definition program "_Z9clear_allPii")
def base := cpp_select% (Part.formal many.fn 0)
def count := cpp_select% (Part.formal many.fn 1)
def iteration := cpp_select% (Part.statement (cpp_select% (many.position 0)).statement 0)
def assignment := cpp_select% (Part.statement iteration 1)
attribute [local cpp_resource] slice.focus

/-- At the write after decrement in clear_all, borrow from the incoming
slice and restore it with exactly that element cleared. -/
theorem clearIndexed (γ : GName) (m : Memory) (a : Addr) (g j : Nat) (z : Int)
    (F : Assertion) (xs : List Int) (hit : xs[j]? = some z)
    (ptr : LocalValue m base.id (.ptr a)) (index : LocalValue m count.id (.num j))
    (live : Range m a xs.length) :
    Statement γ program assignment m
      iprop(F ∗ ∃ ys : List Int, ⌜ys = xs⌝ ∗ slice γ a g ys)
      (fun e out w => iprop(⌜e = .fall ∧ m.write (.loc (advance a j)) (.num 0) = .ok out ∧
        w = []⌝ ∗ slice γ a g (xs.set j 0) ∗ F)) := by
  cpp_step
  simp only [Int.zero_emod]
  cpp_spatial

end Erase
