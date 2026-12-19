import Theseus.Library.Reverse.Program
import Theseus.Library.Reverse.Syntax

namespace Theseus.Library.Reverse

def source : Source :=
  ⟨"_Z7reversePii", "d0", "d1", "d2", "d3", fun line col =>
    s!"examples/library/reverse.cpp:{line}:{col}"⟩

theorem matches_program : source.Matches program := rfl

theorem source_valid : source.Valid := ⟨rfl, by decide, by decide, by decide⟩

end Theseus.Library.Reverse
