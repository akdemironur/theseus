import Theseus.Header
import Theseus.Library.Dynamic.Library
import Theseus.Library.Dynamic.Program
import Theseus.Library.Dynamic.ClientSyntax
import Theseus.Library.Reverse.Syntax

/-! Tie the two native imports to the same complete reverse definition
and check the application entry separately from the open call proof. -/

namespace Theseus.Library.Dynamic

def source : Reverse.Source :=
  ⟨"_Z7reversePii","d0","d1","d2","d3",fun row col =>
    s!"examples/library/reverse.hpp:{row+2}:{col}"⟩

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem matching {p : Program} (link : Header.Linked library p) : source.Matches p :=
  link.function rfl

theorem valid : source.Valid := ⟨rfl, by decide, by decide, by decide⟩

def pos (line col : Nat) := s!"examples/library/dynamic_reverse.cpp:{line}:{col}"

def layout : Client.Layout :=
  ⟨"d4","d5",pos,fun j => pos 4 ([26,29,33,37,41][j]?.getD 0)⟩

set_option maxRecDepth 4096 in
theorem entry : Client.Entry program layout source.fn [7,10,20,30,9] 1 3 1 := rfl

end Theseus.Library.Dynamic
