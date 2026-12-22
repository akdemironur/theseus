import ProofEdge
import TemplateChecksum

/-! Abstract exactly one proof argument in the public checksum route. The
local arithmetic proof and the choice of mathematical invariant are independent.
The body executes both writes inside the lifetime of the temporary node.
The caller retains the original invocation judgment including its full cost. -/
namespace Theseus.Tests.ChecksumBridge
open Framework Framework.Recurrence Logic Logic.Indexed Templates RecurrenceCases RecurrenceSource

/-- The entry supplied separately by each arm, with no established pointer
effects or whole-loop conclusion. -/
def Updates : Prop := ∀ {u : Point} {k : Nat} {slots : Slots} {m : Memory},
    checksum.pair.Closed RecurrenceCases.zero k u → k < 65535 → slots.Live checksum.pair u m →
    checksumSite.statement = checksum.loop ∧ ∃ out,
      slots.Effect program checksum.pair checksum.pair.code u (checksum.pair.step u) m out ∧
      checksum.pair.Closed RecurrenceCases.zero (k+1) (checksum.pair.step u)

set_option maxHeartbeats 2000000 in
theorem bridge : Updates → Facts .checksum → Checksum.Goal :=
  cpp_abstract_edge% [RecurrenceCases.checksumStep, RecurrenceChecksum.pairUnderNode,
    RecurrenceChecksum.body, Checksum.traverse, Checksum.call, Checksum.invocation]

#print axioms bridge
end Theseus.Tests.ChecksumBridge
