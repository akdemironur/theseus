# Arithmetic replay at two operation boundaries

The [certificate controller](b1_certificate.py) substitutes one
arithmetic proof inside identical operation text. The audit checks
the types and requires each operation to use its own obligation.
These operations overlap the [pure comparison](b1_projection.md#pure-reasoning).
Their bodies receive no additional application credit.

For the queue, `omega` or a checked linear trace proves signed addition
and a strict one-turn bound under the capacity limit of 2^30. The
result covers linked push and pop lookups, tail and head expressions,
guarded count changes and remainder safety through `QueueVC`.
For `next_code`, direct width reasoning or modular replay covers the
signed result of incrementing via unsigned 32-bit arithmetic, including
the signed maximum. The linked reference specification includes the
write. Cast rules and representability remain explicit.

## Checked projections

| Operation | Tactic input | Trace input | Tactic all | Trace all | Reports |
|---|---:|---:|---:|---:|---:|
| Queue | 163 | 460 | 370293 | 370688 | 56 |
| Next code | 470 | 691 | 370246 | 370646 | 38 |

Input columns count lexical tokens in `CertInput`. The full inventories
include original sources, emitted code, shared support, arithmetic
controls, audit and the trace producer where used. The four projections
elaborated and replayed 14 named modules and checked 94 assumption reports.
A literal certificate increased source cost on both sites.

The positive proof cannot see the suggestion engine. Downstream
`CertProposal` checks that the producer recovers the exact traces and
returns unknown for stronger or unsupported requests. Their Lean-checked
node counts are 6 and 8 for the linear obligations and 5 and 9 for the
modular pair. The tactic route has the same rejection tests without
the suggestion module.

Controls include malformed steps, a negative weight, circular evidence,
irrelevant references and hidden dependencies through an opaque value
and local instance. Citing a supplied row can be syntactically valid.
A concrete valuation refutes the missing premise required by replay.
Run `python3 -IB -W error verification/deterministic/test_b1_certificate.py -v`
for five process-free tests. The four [resolver slots](b1_resolver.md)
remain independent of these development observations.
