import StrideCaller
import StrideInstall

namespace Theseus.Tests.StrideClient
open StrideInput Logic

theorem linked : Header.Linked StrideSource.program program := by
  constructor <;> first | rfl | decide

def Main := VerifiedMain program (· = 22) (fun _ => False)
theorem close (operation : InferStride.Linked) : Main :=
  caller (operation linked)

#print axioms linked
#print axioms close
end Theseus.Tests.StrideClient
