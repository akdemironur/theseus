import Theseus.Library.Mini.ClientReuse
import Theseus.Library.Mini.ClientNoGrowth

/-! Open caller derivation from the imported main shape and the
abstract method contracts. The stronger continuation requires all
storage retired at the return from main. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {c : Views} {g : File} {a : Input}

def suffix (g : File) (a : Input) : Code :=
  (redundant g 33 a.noOps).map Instr.exec ++
    [.exec (.ret (some (answer g (33+a.noOps.length)))),.leave,.endCall "main" .int]

theorem safeSuffix (g : File) (a : Input) :
    Object.Ordinary (suffix g a) ∧ Safe (suffix g a) ∧ Free (suffix g a) := by
  unfold suffix
  generalize redundant g 33 a.noOps = ss
  induction ss with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | cons _ _ ih => exact ⟨ih.1,ih.2.1,ih.2.2⟩

theorem complete (entry : Entry p g a) (ok : Valid g a) (spec : Spec p c) :
    Complete p a.answer := by
  intro γ Φ last
  unfold Entry script at entry
  simp only [List.append_assoc] at entry
  refine enterScript _ entry spec ok ?_
  simp only [List.map_append,List.append_assoc,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]
  intro d m h room x y
  have ⟨ord,safe,free⟩ := safeSuffix g a
  refine fill spec ok h x y ?_ ?_ room ?_
  · exact ord
  · exact safe
  intro q u word after pair size
  refine rollbackRule spec ok after pair ?_ ?_ size ?_
  · exact ord
  · exact free
  intro ptr v word frame ready
  apply reuseRule spec ok frame pair ord safe ready
  intro r mid word current same contents length cap bound
  have budget := ok.room
  rw [← same]
  apply reserves spec ok current cap ok.noGrowth (fun _ _ => rfl) (by omega)
  intro final valid frontier
  apply answerRule spec ok valid contents (by omega)
  intro out live cost
  exact close spec live (Input.legal ok) (by omega) last

end Theseus.Library.Mini.Caller
