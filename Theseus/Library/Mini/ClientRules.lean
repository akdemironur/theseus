import Theseus.Library.Mini.ClientStart
import Theseus.Library.Mini.ClientRetire
import Theseus.Logic.ReturnRules

/-! Open caller derivation from the imported main shape and the
abstract method contracts. The stronger continuation requires all
storage retired at the return from main. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Complete (p : Program) (answer : Int) :=
  ∀ (γ : GName) (Φ : Post),
    (∀ out events, out.scopes = [{}] → EmptyScope.reclaimed out →
      iprop(heap γ out ⊢ wp p (.live ending [.num answer] out) events Φ)) →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Φ)

theorem Complete.verified {p : Program} {answer : Int} (run : Complete p answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  apply run
  intro out events sc _
  have empty : out.actions = [] := by simp [Memory.actions,sc,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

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

/-- Main entry shared by the rollback and history scripts. The caller
chooses every statement following the local declarations. -/
theorem enterScript {γ : GName} {Φ : Post} (rest : List Stmt)
    (entry : initial p = .live [.exec (.block (prologue g a ++ rest)),.endCall "main" .int] [] {})
    (spec : Spec p c) (ok : Valid g a)
    (next : starts p c γ g a (rest.map Instr.exec ++ [.leave,.endCall "main" .int]) Φ) :
    initialWorld γ (initial p) ⊢ wp p (initial p) [] Φ := by
  rw [entry]
  apply To.wp Arguments.block
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans (heap.transport (m := {}) (out := ({} : Memory).enter)
    (fun _ _ present => present) rfl) ?_
  rw [List.map_append,List.append_assoc]
  exact start spec ok next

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
