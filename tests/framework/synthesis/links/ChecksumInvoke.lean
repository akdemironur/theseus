import ChecksumPublic
import ChecksumTraversal
import ChecksumLaw
import ChainCompareCaller
import RemoveMode

/-! The numeric facts, split equation and outer frame meet at the very
same returned store. Only the four fields of Residual cross to the frame. -/
noncomputable section
namespace Theseus.Tests.SumProof
open Library Library.IntList Logic Logic.Indexed Templates
open Iris Iris.BI
local bi (IProp CppGF)

def LinkedCall := ∀ {p : Program}, Header.Linked RecurrenceSource.program p →
  SumClient.Loan p AuxiliaryChecksum.splitResult

theorem same : SumClient.Loan RecurrenceSource.program AuxiliaryChecksum.splitResult =
    ChainCompare.Checksum := rfl

theorem realize (frame : FrameLaw) (law : ChainCompare.Law) (arm : Facts .checksum) :
    LinkedCall := by
  intro p link γ s xs ys m k vs live bound room phase
  rw [ChainCompare.restore law]
  intro i order stack given
  apply Rule.inspect (representation.ready live.1)
  intro h
  obtain ⟨out,full,residual,path⟩ :=
    SumProof.execute (i := i) link arm h live.2.1 bound room phase given
  have changed := frame h full (outside residual)
  refine Rule.lift (out := out) (exit := .value (.num (RecurrenceChecksum.answer (xs ++ ys))))
    path ?_
  have swap := representation.exchange (γ := γ) h.layout full
    (fun _ member => .inl (inside_reverse.mp member)) changed.same
  iintro R
  imod swap $$ R with ⟨W,P⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,changed,full.live (changed.dead _ live.2.1)⟩

end Theseus.Tests.SumProof
