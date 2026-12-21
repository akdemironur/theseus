# Substituting a bounded accumulator

The [countdown C](../equal.md) preserves the four-slot construction
allowance of [the original A](../accumulator.md). It needs **814 more
mechanical tokens and 1,011 more authored tokens** for the two clients
together. The two-field provider D checks under its own allowance of
five and fails the four-slot comparison. Keep the cheaper A proof for
this workload. This is a development comparison of three implementations.

## Statements and controls

The old and new one-field clients use the same compiled `step` and
`refuse` theorems. Each constructor installs a receiver and one field
and retires two parameters. Each method spends one more slot. Final
counts include the initial null slot and all retired indices.

| Provider | Constructor | Step slots and result | Refuse slots and result | Allowance |
|---|---:|---|---|---|
| A, current value | 4 | 7, normal 4 | 8, normal 10 | reference |
| D, base plus accepted | 5 | 8, normal 4 | 9, normal 10 | fails |
| C, remaining capacity | 4 | 7, normal 4 | 8, normal 10 | matches |

[The provider](../../../../tests/framework/pair/EqualProvider.lean)
derives the private bound and reflects the refusal test, value, observer
and successor. Public rules retain the receiver, permitted writes,
frame, empty event word and exact slot charge. [The links](../../../../tests/framework/pair/EqualLink.lean)
establish the complete reclamation and safety judgments before the
[execution witnesses](../../../../tests/framework/pair/EqualWitness.lean)
are imported. [The comparison](../../../../tests/framework/pair/EqualResults.lean)
joins both outcome equivalences and pairs the complete judgments.
Its controls reject a stronger positive-capacity premise, permitting
either Boolean result, the fifth slot and stale method bodies. A second
control rejects literal linkage after the field moves to `d6`. The
[dependency audit](../../../../tests/framework/pair/EqualAudit.lean)
separates the old methods, new implementation, consumers and executions.
These are the existing checked results. The cost reader checks their
source pins, charge statements and control anchors.

## Effort

M counts proof, adapter and hint tokens. U follows the project meter
and adds specifications, models, representation, invariant and domain
lemmas. H counts all handwritten Lean in the indicated scope, including
setup and audit. The table shows tokens with physical lines in parentheses.
Overlap counts once per scope.

| Scope | M | U | H |
|---|---:|---:|---:|
| A | 7,312 (630) | 9,949 (815) | 10,557 (966) |
| D | 9,938 (788) | 12,886 (991) | 13,492 (1,138) |
| C | 8,126 (684) | 10,960 (886) | 11,698 (1,061) |
| Common to all three | 3,489 (298) | 5,327 (418) | 5,583 (474) |
| A and C union | 10,412 (896) | 13,343 (1,106) | 14,239 (1,334) |
| All three, selected spans | 16,861 (1,386) | 20,902 (1,679) | 22,095 (1,974) |
| All 21 modules | 21,598 (1,746) | 25,639 (2,039) | 29,349 (2,580) |

The [matrix](../../matrix/plan.json) asks for direct, manual realization
and checked matching. The available proofs use all three in sequence.
The table prices each component as M / U. None of those columns is
a separately closing alternative.

| Provider | Direct operations and construction | Manual representation, effects, records and cleanup | Checked reselection | Client, contract, link, adequacy and outcome |
|---|---:|---:|---:|---:|
| A | 553 / 553 | 2,643 / 3,420 | 1,106 / 1,106 | 3,010 / 4,870 |
| D | 2,140 / 2,140 | 3,345 / 4,433 | 1,439 / 1,439 | 3,014 / 4,874 |
| C | 1,202 / 1,202 | 2,764 / 3,738 | 1,154 / 1,154 | 3,006 / 4,866 |

Both A and C use guarded method rules. D has a direct operational
derivation for its two fields. A and D apply `cpp_construct`. C needs
a checked binary subtraction and explicit constructor adapter. Its local
macro costs 149 hint tokens. Construction, ticket publication and lifetime
record assembly together cost 695 M for A, 753 for D and 1,362 for C.
The old one-field retirement contributes 1,064 M to both A and C.
C also supplies 139 domain tokens for the contract implications.
`Native.query`, `cpp_select%` and `Checked` discharge binding and
signature checks. The public interpretation, indexed rules and lifetime
records remain manual. The checked selector alone cannot prove a changed
body. The independent three-strategy ablation is unavailable. A's
standalone header proof does not prove a client executable.

### Reuse and marginal charges

The client spans cost 2,642 M / 3,491 U and the common public contracts
989 U. Both clients together cost another 72 / 94 in link spans for A
or 76 / 98 for D and C. Each provider charges 164 M for adequacy and
52 M for witnesses. Outcome assembly costs 80 M for A and D and 72 M
for C. These charges are already in the table.

| Provider | Step first M / U | Then refuse | Refuse first M / U | Then step |
|---|---:|---:|---:|---:|
| A | 6,916 / 9,455 | 396 / 494 | 6,950 / 9,491 | 362 / 458 |
| D | 9,538 / 12,388 | 400 / 498 | 9,572 / 12,424 | 366 / 462 |
| C | 7,725 / 10,461 | 401 / 499 | 7,759 / 10,497 | 367 / 463 |

Adding C after A costs 3,100 M / 3,394 U. In reverse order A adds
2,286 M / 2,383 U. Adding D after either costs 6,449 M / 7,559 U.
Whole linked-module imports within the reviewed Lean files cost
14,072 H for A, 14,122 for D and 16,642 for C. At the exact outcome
roots A and D share a 22,295 H closure. C imports both for comparison,
raising that to 27,322. The full 21-file count also includes both
dependency audits. Outside the selected spans are 2,719 standalone
tokens, 1,723 controls, 188 comparison, 107 unused wrapper and 2,517
audit tokens. The eight separately inventoried framework and audit
helpers add 9,714 tokens. This support sample excludes other transitive
imports, native tool code and packaging.

The three implementations and both mains comprise 151, 163 and 153 C++
tokens respectively when each header is paired with both mains. This
gives 65.89, 79.06 and 71.63 U per implementation token. The common
umbrella and included count header add 294 C++ tokens to the import
scope. C++ and generated output remain separate from Lean authorship.

## Existing development observations

These figures come from the archived one-thread commands for the matching
sources and objects. Each row covers both clients. Times in seconds are
individual final file observations. Absolute times used different runs,
dependency states and timers. C's lifetime imports the existing one-field
proof. No per-caller runtime, speedup or break-even follows.

| Provider | Lifetime module | Link module | Link object bytes | Generated Lean tokens | Generated object bytes |
|---|---:|---:|---:|---:|---:|
| A | 1.31 | 4.23 | 92,328 | 45,626 | 4,218,736 |
| D | 1.09 | 4.56 | 98,760 | 47,840 | 4,373,136 |
| C | 0.62 | 4.39 | 494,688 | 45,278 | 4,194,448 |

The public consumer took 1.16 s once. Generated counts cover nine
translations, each provider's header and its two executables. The 21
handwritten modules produced 5,268,640 object bytes. Of 50 retained
development elaboration records, 15 failed on earlier revisions.
C's three repairs addressed conditional arithmetic, unfolding the computed
initializer value and an explicit value-constructor contradiction. The
archive does not establish first-pass closure, proof-node counts, a full
attempt denominator or paired noise. Classify this as interactive guided
work. No automatic or clean acceptance credit follows.

## Recompute the source inventory

```sh
c=verification/deterministic/pair/substitution-cost
python3 -I -B "$c/count.py"
python3 -I -B "$c/test.py"
```

[charges.py](charges.py) assigns every line once. Each entry gives the
inclusive end line, scope, category and role. A, D and C select providers,
`*` selects all and `X` keeps whole-file supplements. Suffix 1 selects
step and 2 selects refuse. Letter categories are defined at the top.
Helper declarations count with their implementation. Explicit public
statement lines are specifications. The reader reuses the
[span policy](../../applications/costs/spans.py), cross-checks unions
against [effort](../../../../scripts/framework_measure.py) and follows
flat imports among the reviewed files. Times and object observations are
archival only. Neither command runs Lean, importers or benchmarks.
