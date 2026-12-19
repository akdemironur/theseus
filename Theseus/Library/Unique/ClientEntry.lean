import Theseus.Library.Unique.Links
import Theseus.Library.Unique.ClientSyntax

namespace Theseus.Library.Unique
open Caller

theorem entryA : EntryA programA (source "examples/library/unique_a.cpp") 42 := by rfl
theorem entryB : EntryB programB (source "examples/library/unique_b.cpp") 10 20 22 := by rfl

end Theseus.Library.Unique
