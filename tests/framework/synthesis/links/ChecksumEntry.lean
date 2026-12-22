import ChecksumProgram
import RecurrenceSource
import Theseus.Library.IntList.Library
import Theseus.Header

namespace Theseus.Tests.SumClient

theorem linked : Header.Linked Library.IntList.library SumInput.program := by
  constructor <;> first | rfl | decide

theorem checked : Header.Linked RecurrenceSource.program SumInput.program := by
  constructor <;> first | rfl | decide

#print axioms linked
#print axioms checked
end Theseus.Tests.SumClient
