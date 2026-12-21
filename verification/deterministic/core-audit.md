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
