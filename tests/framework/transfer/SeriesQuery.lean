import PublicEntry
import RecurrenceSource
import Theseus.Framework.SelectionMode

/-! Public calibration of the composition script. Provider proofs are
absent here. Both sites select the same signed specialization. -/
namespace PublicCalls.Example
open Theseus Theseus.Tests.RecurrenceSource Theseus.Framework

def method := cpp_select% (select program_declarations (.free "series")
  (some "int (int) noexcept"))

def point (col : String) : Info :=
  ⟨.int,.prvalue,"tests/framework/transfer/SeriesClient.cpp:4:" ++ col⟩
def here : Site := ⟨point "17",point "10",point "24"⟩
def result (n : Int) : Result := ⟨n,3,fun _ => []⟩

theorem shape : Entry program here method.key method.key 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem pending (left : Contract program method.key 3 (result 8))
    (right : Contract program method.key 8 (result 40)) :
    Complete program (thenResult (result 8) (result 40)) :=
  client shape left right (by decide)

theorem wrong : ¬Entry program here method.key method.key 4 := by
  intro other
  have bad := shape.body.symm.trans other.body
  cases bad

#print axioms shape
#print axioms pending
#print axioms wrong
end PublicCalls.Example
