# Checking the shared proof rules

The [client test](../../tests/LogicClients.lean) opens the loop,
transport, revalidation and pure rules before linking applications. It
rejects any imported application, trial or test module. The
[interface test](../../tests/LogicInterface.lean) applies a two-premise
linear certificate to a signed increment. Once the certificate yields
the upper bound, the proof clears both inequalities before discharging
the store. At `n = limit = INT_MAX` the weakened guard still holds.
The companion theorem rules out every certificate of the same bound
under that guard.

## Imports and proof terms

The [dependency test](../../tests/LogicDependencies.lean) and
[axiom inventory](../../tests/Audit.lean) import 47 additional roots.
Their transitive closure includes all 109 framework modules added
between `3ad4f14` and `9a15e77`. The import check rejects application
and trial modules and the listed logic examples even when their
declarations are unused.

* 52 modules use the default barrier against library imports.
* 57 modules have 18 distinct sets of allowed library dependencies.
  Each set must equal the transitive library imports of each root
  assigned to it. Extra imports and unused allowances both fail.
  For example, the search schema uses the search cost and public
  definitions. This dependency still counts when pricing support.
* [SegmentCut](../../Theseus/Logic/SegmentCut.lean) contains the two
  generic facts about prefixes and factorization. Lifetime composition
  can split an actual execution without importing the guard example.
  The example continues to use the same two theorems.

The term check follows types, values including opaque proofs, and
inductive constructors. It rejects witness dependencies and admits
only `propext`, `Classical.choice` and `Quot.sound` as axioms. It checks
direct appearances of `Policy.fixed` before traversing constructors.
Seven named [lowering](lowering-clauses.md) claims use `Steps`. Each
has a separate check that also requires the source step image, matched
move, prefix simulation and ledger walk. All other roots retain the
ban on `Steps`, including other declarations in those modules.

## Fixture review

From the project root run
`python3 -B scripts/framework_surface.py --fixtures-only --report "$out"`
with `out` set to a new report filename. This source check needs no
compiled project. It scans the existing five public tactic names,
`cpp_invoke` and `cpp_install` and records the positions of all
`cpp_` tokens in the selected source text. The separate term walk in
[the audit](../../scripts/framework_surface.py) still checks proof
dependencies and registrations.

In the 376 selected files the scanner found 1,833 tokens including 115
uses of the five public names. The [review list](../SurfaceFixtures.tsv)
pins 126 files that also contain machine terms, syntax, identifiers or
coordinates. In 115 files those terms belong to supporting material with
no public invocation. For the other 11 files the reader separates the
selected declaration from surrounding material. Its report retains
1,935 category and line pairs in support and 17 within the selected
declarations. This includes the low-level callers and effect proofs for
[three more links](b1_links.md#three-more-executable-callers), two
[owner controls](pair/bad-owner.md) and the equivalent and changed
unique-ownership method bodies. The
[Queue comparison](../../tests/framework/residual/ResidualDispatch.lean)
specifies source positions and outgoing instructions for four rows per
method. The [checksum comparison](../../tests/framework/synthesis/edges/ChecksumBridge.lean)
names a memory premise, a loop and two earlier proof declarations.
Neither introduces a public invocation. The two
[current binder proofs](pair/current.md) each use a receipt and a
retained proof. Their execution syntax stays visible. For example,
the [signed proof](../../tests/framework/pure/Certified.lean) still
uses a literal declaration ID inside its proof. The
[count provider](count.md) reads source positions from the selected
expressions. Its independent table remains visible in the controls.
When the call selector moved into `CountResolve`, the inventory retained
the separate proof material in `CountExpressions`. The
[public entry controls](../../tests/framework/public-entry/BoundaryControls.lean)
use a block pattern outside both caller invocations. The scanner records
the pattern and checks the two call sites without an exemption.

The [paired constructor jobs](../../tests/framework/derived/owners/README.md)
keep both open commands and installations separate from the execution
contract and audit. The latter includes a module named `invoke` in its
exclusion list. It is a lexical hit. The depth and checksum checks,
two erase modules, queue residual and tree sweep also remain visible
with their own syntax, physical annotations or execution rules.

The [controls](../../tests/framework_surface.py) reject changed hashes,
extra calls, truncated spans, missing roots, unrecognized roles, and
duplicate paths. They reconstruct the original source hits from both
parts. This lexical inventory alone confers no automation credit.

## Controls

The loop proof must use the joint advance, charge and cleanup rules.
Transport must use mapped steps and events, actual invocation and
destruction. Receipt reconstruction must use revalidation under the
final bindings. Linear replay must use coefficient checks and the
validity lemmas. The [signature reference](../../docs/LogicSignatures.md)
gives the exported types.

Focused development checks traversed 10,747 declaration records in
those 109 modules and checked 24 new axiom reports. Five negative
controls prohibited a used library import, joint advance, mapped
steps, revalidation and target steps in turn. Each failed on the
expected dependency. These counts concern the added checks only.
The project entry points remain [the check script](../../scripts/check.sh)
and the [source version list](../../docs/LogicVersion.sha256).
