import Theseus.Library.Mini.HistoryClient
import Theseus.Library.Mini.HistoryProgram

/-! Match both declarations and each handler to the separate history
translation unit. The first two pushes and saved address are the shared
client prologue. -/
namespace Theseus.Library.Mini.History

def file : Caller.File :=
  let pos := fun row col : Nat => "examples/library/history.cpp:" ++ toString row ++ ":" ++ toString col
  ⟨"d35","d36","d37","d38","d39","d40","d41",pos,pos 5 20,pos 6 22⟩

def input : Caller.Input := ⟨6,13,false,0,0,3,5,[]⟩

def lines : List Line :=
  [⟨"d40",file.pos 11 9,.reserve false 7 (file.pos 11 19)⟩,
   ⟨"d41",file.pos 12 9,.reserve true 1048577 (file.pos 12 24)⟩,
   ⟨"d42",file.pos 13 9,.capacity⟩,
   ⟨"d43",file.pos 14 9,.reserve true 12 (file.pos 14 24)⟩,
   ⟨"d44",file.pos 15 9,.reserve false 0 (file.pos 15 19)⟩,
   ⟨"d45",file.pos 16 9,.size⟩,
   ⟨"d46",file.pos 17 9,.clear⟩,
   ⟨"d47",file.pos 18 9,.reserve false 19 (file.pos 18 19)⟩]

set_option maxRecDepth 8192 in
theorem entry : Entry historyProgram file input lines (file.pos 19 10) := by rfl

theorem admissible : Caller.Valid file input := by
  constructor
  · decide
  · unfold Logic.Fits;decide
  · decide
  · decide
  · decide
  · intro n h; cases h
  · decide

theorem valid : ∀ l ∈ lines, l.valid := by
  intro l mem
  simp only [lines,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Line.valid,Logic.Fits] <;> decide

theorem result_eq : output lines = 19 := rfl

end Theseus.Library.Mini.History
