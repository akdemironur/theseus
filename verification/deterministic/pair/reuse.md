# Checked local replay on the two fixed edits

## Scope and commands

Use the [pair](README.md), [transport](transport.md) and
[edit inputs](edits.md) instructions from this directory, retaining the
absolute paths of the existing outputs. Set `ref` to the pair, `proofs`
to the transport output and `edits` to the edit directory. Run the
following from the repository root.

```sh
set -eu
export LEAN_NUM_THREADS=1
file=Theseus/Framework/Revalidate
lake env lean -j1 -o ".lake/build/lib/lean/$file.olean" "$file.lean"
bash verification/deterministic/pair/reuse.sh "$ref" "$proofs" "$edits" "$parent/reuse"
```

The focused check records module resolution and object identity, per-file
compilation and kernel logs. It checks the original input manifest, both
edited sources, stale-source controls and exact name coverage for the
printed axiom reports. The development check produced 85 reports from
eight consumers and 12 kernel acknowledgements.

## Theorem

[Revalidate](../../../Theseus/Framework/Revalidate.lean) defines a finite
tree with a result type and a separate trace type for each constructor.

| Operation | Recorded input | Fresh selection |
|---|---|---|
| `site` | Exact key, parameters, signature, selected subtree, unique match and position check | Successful focus or absence. Only success is complete. |
| `call` | All matching functions in order and constant flag | Complete lookup including absence. The consuming rule checks the required cardinality. |
| `layout` | All records of that name | The unique row for a complete plan. |
| `search` | Ordered rule table, priorities, costs, fuel and disabled rules | First eligible best rule with the required input, resource, lifetime, exit and charge signature. Reject an insufficient scan budget. |
| `both` | Both traces | Both answers. No missing child is representable. |

`Plan.coverage` proves that equality of the traces implies equality of
fresh resolution. `Plan.Checked.revalidate` preserves a validated local
proof after checking the final binder arguments, substitutions and
complete trace. `Checked.use` returns the fresh selection equality and
the reconstructed judgment at the recorded answer, with a separate
current premise. `Checked.reconstruct` gives the statement at the fresh
answer. The proof abstraction can use only its fixed law, typed arguments
and answers. Any additional program-specific premises in that law have
to be supplied independently for the current import.

A rule ID is data. The kernel checks the actual application and its
dependencies. The checker compares the full policy and refuses even a
harmless change in an unused candidate. An unresolved recorded hole
prevents acceptance. The trace does not detect omitted reads by arbitrary
Lean tactics. The resolver covers only the listed operations. Its rule
table does not model arbitrary changes to the Lean environment.

## Two changed parents

* [Count](../../../tests/framework/edits/ReuseCount.lean) constructs the
  miss, comparison, frame and progression proof once inside `parent`.
  The old hit uses the increment rule. The edited hit calls assignment
  and checked addition on the selected operands. Both orders and the
  signed bound are obligations. The result covers one iteration of the
  signed raw pointer specialization at arbitrary admissible cursors.
  Other materialized bodies have only the structural comparison here.
* [Reset](../../../tests/framework/edits/ReuseReset.lean) constructs the
  null arm once, including construction, ownership transfer into the
  temporary, deletion, the observed destructor and seven retired slots.
  The non-null arm costs two before the edit and three afterwards. Both
  parents consume the old resources, require the incoming asset and
  return the new resources under the original caller frame. Selection
  checks the entire current method and constructor. The destructor
  lookup is shared with the B transport certificate.
* [Controls](../../../tests/framework/edits/Rejection.lean) cover
  preference, ties, repricing, options, insufficient fuel, substitutions,
  capture, negative lookup, duplicate definitions, changed lifetime
  and edited siblings. [Witnesses](../../../tests/framework/edits/ReuseChecks.lean)
  include concrete cursor inputs and issued tickets for two independent
  allocations. Removing the destructor body defeats both transport
  and replay despite an unchanged signature. The dependency checks
  require both reconstruction and the changed siblings, and exclude
  candidate choice from the validation predicate.

These are paired local proofs in one environment. Both selected old
and current programs are in scope. The immutable receipts are Lean data.
The unchanged proof is a local implication within each parent. The
selection theorem does not establish lower measured search or elaboration
work. Persistent receipt exchange between separate builds, whole-module
maintenance measurements, live editor controls and the full edit series
are additional obligations. [Observers](../../../tests/framework/edits/Observers.lean)
checks the independent methods separately in preparation for those trials.
