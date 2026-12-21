import ChainCompareCaller
import ChainCompareLibrary
import ChainCompareManual
import ChainCompareSearch

namespace Theseus.Tests.ChainCompare

theorem libraryOp : Operation := realize byLibrary
theorem manualOp : Operation := realize byHand
theorem generatedOp : Operation := realize bySearch

theorem libraryReverse : Reverse := caller libraryOp
theorem manualReverse : Reverse := caller manualOp
theorem generatedReverse : Reverse := caller generatedOp

theorem libraryChecksum : Checksum := splitCall byLibrary
theorem manualChecksum : Checksum := splitCall byHand
theorem generatedChecksum : Checksum := splitCall bySearch

#print axioms libraryOp
#print axioms manualOp
#print axioms generatedOp
#print axioms libraryReverse
#print axioms manualReverse
#print axioms generatedReverse
#print axioms libraryChecksum
#print axioms manualChecksum
#print axioms generatedChecksum
end Theseus.Tests.ChainCompare
