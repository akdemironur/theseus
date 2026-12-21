import UniqueContract
import Theseus.Library.Unique.Witness

namespace TransferCheck
open Theseus Logic Framework.SpecCheck Library.Unique

theorem moved : source.Actual start done := by
  obtain ⟨a,path⟩ := historyA
  exact ⟨entryA,_,⟨a,rfl⟩,path⟩

cpp_check_spec released on source against transfer checks (.witness start done) :=
  by cpp_spec [moved,transfer,Fits]

cpp_check_spec wrongInventory on source against retained checks (.counterexample start done) :=
  by cpp_spec [moved,retained,transfer,Fits]

theorem retainedIsFalse : ¬Correct source retained := refuted wrongInventory

end TransferCheck
