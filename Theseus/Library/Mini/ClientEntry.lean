import Theseus.Library.Mini.ClientStart
import Theseus.Library.Mini.ClientRetire
import Theseus.Library.Mini.ClientSave
import Theseus.Library.Mini.ClientBinary
import Theseus.Logic.ReturnRules

/-! The shared local declarations and lifetime boundaries of both
clients. The continuation takes an arbitrary statement list. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def ending : Code := [.jump .ret,.endCall "main" .int]
def returning : Code := [.jump .ret,.leave,.endCall "main" .int]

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

end Theseus.Library.Mini.Caller
