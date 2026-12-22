# Two clients of the same operations

[The adapter comparison](b1_adapter.py) keeps the public client
theorems fixed across three ways of supplying their operations.
Each pair reaches both `InstalledPair.verifiedA` and
`InstalledPair.verifiedB` at the exact `VerifiedMain` result.
The [deterministic libraries](pair/baseline-comparison.md)
also expose `paidA` and `paidB` at `Complete` with the public
slot counts and event words.

| Site | First return | Second return | Slots in the two `Complete` judgments |
|---|---:|---:|---|
| Queue | 0 | 20 | Outside these endpoints |
| Unique | 42 | 20 | Outside these endpoints |
| A, accumulator | 4 | 10 | 7 and 8 |
| B, transfer and recovery | 12 | 18 | 15 and 26 |
| C, equal-cost countdown | 4 | 10 | 7 and 8 |

## What the generator supplies

The handwritten route supplies the methods directly. The bundle
route uses the concrete operation record. The generated route for
Queue and Unique consumes [structural laws](../../Theseus/Framework/Structural.lean).
A and C use a checked affine simulation. For B a local selector
assembles the installed operations, lifetime and disposal proofs by
type. It still requires the hand-authored operation proofs and layout.
In every case the selected open clients remain separate from the
native bindings. B retains the ordered recovery event.

The tactic only considers the explicitly provided local proofs.
It strips metadata before comparing proposition heads and requires
definitional equality on the full type. It rejects unresolved types
and requires a unique match. The handwritten and bundle proofs load
this tactic downstream for rejection tests. Every arm checks both
missing and ambiguous operations. Further controls derive a
contradiction from a lost frame or wrong charge in the actual
observer postcondition. The dependency audit rejects indirect
registrations through hidden implementations and forwarding a
previous result. C additionally checks the changed provider,
preserved caller selections and equal startup charges.

## Source costs

For each cell the first value counts the projected application and
the second counts the positive closure including that application.

| Client pair | Handwritten | Bundle | Generated |
|---|---:|---:|---:|
| Queue | 188 / 264,347 | 134 / 264,049 | 241 / 293,650 |
| Unique | 212 / 291,558 | 126 / 291,172 | 267 / 305,324 |
| A | 218 / 358,860 | 170 / 358,812 | 242 / 361,616 |
| B | 320 / 348,760 | 360 / 348,800 | 388 / 349,116 |
| C | 229 / 406,699 | 173 / 406,643 | 251 / 409,430 |

The concrete bundle minimized application tokens on four pairs.
Direct arguments were shortest for B. Generating the registration
proof increased the application size on all five pairs.

The measured application includes both terminal links. The positive
source closure includes imported proof support, its C++ translations
and the projected sources needed by those links. All prices are
comment-stripped tokens. In the separate full bill every inspected
source file, template, tool, translation, generated source, and
control is charged. The controller subdivides the positive closure
by adding the two terminal links in both orders. A second subdivision
does the same for two selected method bodies. Each puts the other
declarations and unused methods in the initial charge. These are
sensitivity calculations on one union. They do not represent separate
timed installations or establish an adoption decision.

## Checks

All 15 projected pairs passed named kernel checks on 72 modules.
The reader checked 155 axiom reports. The first draft exposed an
ambiguous name for Unique's observer. The control now qualifies
the name. Comparing proposition heads also required stripping Lean
metadata from both sides. The final five groups use the same selector.
Development used prepared dependencies and twelve prepared native
modules whose source identities were checked. The controller requires
native production and readback and supervised observation separately.

For process-free checks from the repository root run
`python3 -IB -Werror verification/deterministic/test_b1_adapter.py -v`.
To inspect the 15 proof recipes use `b1_adapter.assign` with the
[shared projection instructions](b1_projection.md#scope-and-reproduction).
The receipt reader checks the source identities, axiom rosters and
rejection markers. Execute each generated input with its own import
graph and the matching program definitions. The [resolver](b1_resolver.md)
keeps 14 precedence edges between these jobs.
