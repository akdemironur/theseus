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

end Erase
