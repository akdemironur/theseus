import TemplateChecksum
import ChainCompareCaller
import RemoveMode

/-! A second use for the generated chain equation. Use the split
postcondition at an arbitrary caller-chosen source cut. -/
noncomputable section
namespace Theseus.Tests.InferSplit
open Framework Logic Logic.Indexed Library Library.IntList Templates
open Iris Iris.BI
local bi (IProp CppGF)

theorem realize (law : ChainCompare.Law) (arm : Facts .checksum) :
    ChainCompare.Checksum := by
  intro γ s xs ys m k vs live bound room phase
  rw [ChainCompare.restore law]
  intro i order stack given
  apply Rule.inspect (representation.ready live.1)
  intro h
  obtain ⟨out,ready,changed,path⟩ :=
    Checksum.call (i := i) arm h live.2.1 bound room phase given
  refine Rule.lift (out := out) (exit := .value (.num (RecurrenceChecksum.answer (xs ++ ys))))
    path ?_
  have swap := representation.exchange (γ := γ) h.layout ready
    (fun _ member => .inl (inside_reverse.mp member)) changed.same
  iintro R
  imod swap $$ R with ⟨W,P⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,changed,ready.live (changed.dead _ live.2.1)⟩

/-- Re-establish the ticket equation at an arbitrary endpoint. No prior
proof translating a completed invocation is a premise. -/
theorem helper : ChainCompare.Law := by
  intro γ xs b
  fail_if_success cpp_aux_lookup
  cpp_aux

theorem applyHelper (arm : Facts .checksum) : ChainCompare.Checksum := realize helper arm
theorem assisted : ChainCompare.Checksum := by infer_all .checksum using applyHelper

#print axioms helper
#print axioms assisted
end Theseus.Tests.InferSplit
