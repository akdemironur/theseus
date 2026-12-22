import ChecksumCaller
import ChecksumEntry
import ChecksumInvoke
import Theseus.Library.IntList.Implementation

noncomputable section
namespace Theseus.Tests.SumClient
open Logic Logic.Indexed Library Library.IntList Library.IntList.Caller
open SumInput SumProof AuxiliaryChecksum Iris Iris.BI
local bi (IProp CppGF)

theorem release : Open splitResult := by
  intro γ s x y
  simp only [splitResult,piece,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,
    List.append_nil,top,AuxiliaryCases.relink,show ChainView.shape.issue = node from rfl]
  iintro ⟨C,⟨-,H⟩,-,T⟩
  iframe

theorem install (op : LinkedCall) : Complete SumInput.program 34 :=
  caller release (implementation linked) (op checked)

theorem close (op : LinkedCall) : VerifiedMain SumInput.program (· = 34) (fun _ => False) :=
  (install op).verified

#print axioms release
#print axioms install
#print axioms close
end Theseus.Tests.SumClient
