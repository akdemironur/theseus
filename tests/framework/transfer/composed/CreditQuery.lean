import RecurrenceSource
import BindCalls

namespace PublicCalls.Credit
open Theseus Theseus.Framework Theseus.Tests.RecurrenceSource

def calls := cpp_select% (PublicCalls.bind program_declarations "series" "charge" 3)

def first : Result := ⟨8,3,fun _ => []⟩
def second : Result := ⟨4,1,fun _ => []⟩

theorem pending (one : Contract program calls.first.key 3 first)
    (two : Contract program calls.second.key first.value second) :
    Complete program (thenResult first second) :=
  calls.pending one two (by decide)

theorem reversed :
    accepted (PublicCalls.bind program_declarations "charge" "series" 3) = false := rfl

theorem different {s : Site} : ¬Entry program s calls.second.key calls.first.key 3 := by
  intro bad
  exact (by decide +kernel : calls.first.key ≠ calls.second.key) (calls.entry.matches bad).1

#print axioms pending
#print axioms reversed
#print axioms different
end PublicCalls.Credit
