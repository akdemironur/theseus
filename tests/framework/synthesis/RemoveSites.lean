import RemoveMode
import TemplateStride
import TemplateSeries
import TemplateErase
import TemplateScan
import TemplateReverse
import TemplateChecksum

/-! Four proofs at each original public type. Each invocation of a
physical proof receives a freshly assembled argument. -/
namespace Theseus.Tests.Remove
open Templates

theorem stride : Stride.Goal := by infer_all .stride using Stride.rule
theorem strideRank : Stride.Goal := by omit_rank .stride using Stride.rule
theorem strideInvariant : Stride.Goal := by omit_invariant .stride using Stride.rule
theorem strideFields : Stride.Goal := by omit_fields .stride using Stride.rule

theorem series : Series.Goal := by infer_all .series using Series.invocation
theorem seriesRank : Series.Goal := by omit_rank .series using Series.invocation
theorem seriesInvariant : Series.Goal := by omit_invariant .series using Series.invocation
theorem seriesFields : Series.Goal := by omit_fields .series using Series.invocation

theorem erase : Erase.Goal := by infer_all .erase using Erase.clear
theorem eraseRank : Erase.Goal := by omit_rank .erase using Erase.clear
theorem eraseInvariant : Erase.Goal := by omit_invariant .erase using Erase.clear
theorem eraseFields : Erase.Goal := by omit_fields .erase using Erase.clear

theorem scan : Scan.Goal := by infer_all .scan using Scan.scan
theorem scanRank : Scan.Goal := by omit_rank .scan using Scan.scan
theorem scanInvariant : Scan.Goal := by omit_invariant .scan using Scan.scan
theorem scanFields : Scan.Goal := by omit_fields .scan using Scan.scan

theorem reverse : Reverse.Goal := by infer_all .reverse using Reverse.operation
theorem reverseRank : Reverse.Goal := by omit_rank .reverse using Reverse.operation
theorem reverseInvariant : Reverse.Goal := by omit_invariant .reverse using Reverse.operation
theorem reverseFields : Reverse.Goal := by omit_fields .reverse using Reverse.operation

theorem checksum : Checksum.Goal := by infer_all .checksum using Checksum.invocation
theorem checksumRank : Checksum.Goal := by omit_rank .checksum using Checksum.invocation
theorem checksumInvariant : Checksum.Goal := by omit_invariant .checksum using Checksum.invocation
theorem checksumFields : Checksum.Goal := by omit_fields .checksum using Checksum.invocation

#print axioms stride
#print axioms strideRank
#print axioms strideInvariant
#print axioms strideFields
#print axioms series
#print axioms seriesRank
#print axioms seriesInvariant
#print axioms seriesFields
#print axioms erase
#print axioms eraseRank
#print axioms eraseInvariant
#print axioms eraseFields
#print axioms scan
#print axioms scanRank
#print axioms scanInvariant
#print axioms scanFields
#print axioms reverse
#print axioms reverseRank
#print axioms reverseInvariant
#print axioms reverseFields
#print axioms checksum
#print axioms checksumRank
#print axioms checksumInvariant
#print axioms checksumFields
end Theseus.Tests.Remove
