# Pricing one destructor read and its two consumers

For this edit the specialized binding costs less. The common record
adds 1,649,775 elaboration and 327,674 kernel heartbeats across the
four successful commands. Most of the difference occurs while building
the record and certifying the reads at the edited site. Dispatch itself
saves 61,458 elaboration heartbeats. This single observation does not
establish a timing advantage or a threshold for adoption.

## Matched input and result

[BindingPrice](../../../../tests/framework/edits/BindingPrice.lean)
starts with `Binding.fresh` for the B destructor. It provides a strong
control. Both projections can already reuse the specialized binding.
[FactPrice](../../../../tests/framework/edits/FactPrice.lean)
creates one `Fact` from that same primitive and uses the record in the
link, edited read capture and dispatch. Neither arm imports the other
or relies on the prior checked map as its producer. Both still supply
the target realization, AB link, fixed replay inputs and current lookup.

[PriceAudit](../../../../tests/framework/edits/PriceAudit.lean)
compares the other five statement expressions for exact equality.
It follows the constructor and projection arguments to each producer
after expanding lets and head beta redexes. It checks transitive
dependencies separately. Both mapped proofs feed `Transported.destroy`
at the same indexed judgment. Two independent contradictions per arm
reject the same changed destructor body. Neither rejection can use
the other. See also [the copy controls](../identity.md). The first
audit referred to an unavailable constant in its forbidden list.
The corrected audit uses the name as a prefix even when that optional
module is absent. Neither measured arm changed.

## One observation

The counters below are raw Lean heartbeats, kept in the units of
[CommandCost](../../../../tests/framework/choice/CommandCost.lean).
The instrument observes synchronous elaboration after imports.
Each command has one kernel interval and no helper or search interval.

| Command | Binding elaboration | Binding checking | Fact elaboration | Fact checking |
|---|---:|---:|---:|---:|
| Produce the source fact | 11,577 | 152 | 805,094 | 243,389 |
| Map through the link | 2,156,687 | 564,383 | 2,159,112 | 564,525 |
| Capture the edited reads | 1,894,999 | 568,884 | 2,810,290 | 653,884 |
| Establish dispatch equivalence | 1,484,578 | 358,187 | 1,423,120 | 357,482 |
| **Total for both successful uses** | **5,547,841** | **1,491,606** | **7,197,616** | **1,819,280** |
| Reject a stale map | 1,782,723 | 261,727 | 1,786,622 | 261,848 |
| Reject stale replay | 1,846,554 | 267,160 | 1,783,926 | 266,484 |

The total charges the producer once. Starting with the map, the
additional cost of revalidation is capture plus dispatch. Starting with
revalidation, the additional cost is mapping. These are two partitions
of the same observation. The two rejection rows are additional charges
given the original producer. Imports, final indexed applications,
axiom reports and replay are outside the counters. The two modules
took 1.46 and 1.64 seconds, the successful audit 5.54 seconds and the
three-module named replay 3.38 seconds. These separate times include
process overhead. The [eight-site comparison](README.md) has a wider
source scope and different producers.

## Read the evidence

From the project root run the following commands.

```sh
d=verification/deterministic/pair/shared-cost
python3 -IB -W error "$d/test_commands.py" -v
python3 -IB -W error "$d/commands.py"
```

The [reader](commands.py) binds six source hashes and the exact
[diagnostic lines](commands.json). It recomputes costs from the nested
intervals, checks the two partitions, and requires 14 axiom reports,
five equalities, both producer traces and three named acknowledgements.
Adding `--evidence "$original"` compares the archived commands, sources,
object receipts, status and outputs at their original paths.
The archive includes an earlier failed audit at slot 03. Only the
successful audit at 04 contributes.

For a separate development observation use the absolute support
directories in [the shared experiment](../shared.md). Make
`Theseus.Framework.Dependencies` available in the project build.
Use a new absolute `price` path outside the project. Use ordinary paths
without whitespace. The runner leaves the arm sources and logs there.

```sh
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$base:$objects:$reuse/objects:$proofs/objects:$ref/oleans:$edits/oleans"
bash "$d/commands.sh" "$price"
python3 -IB -W error "$d/commands.py" --new --evidence "$price"
```

Each observation assumes trusted support objects, toolchain and
collection environment. Source and receipt checks do not establish
their provenance. This experiment supplies no fresh-environment,
paired, cross-project or end-to-end speed claim.
