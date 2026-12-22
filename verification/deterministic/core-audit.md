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

In the first study the [dependency test](../../tests/LogicDependencies.lean) and
[axiom inventory](../../tests/Audit.lean) imported 47 additional roots.
Their transitive closure included all 109 framework modules added
between `3ad4f14` and `43a1ce8`. The import check rejects application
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

## Current module coverage

The previous comparison stopped at `43a1ce8`. Through `71c187d` the source
tree gained 37 more framework modules. Five were already reachable.
Adding eight framework roots and the owner observation application to
both inventories brought in the missing 32 framework modules and one
application. The application imports the rule for returning from a
nested scope. The 57 explicit library allowances still have the same
18 dependency sets.

We compared the actual module names and paths reported by
[ReplayInventory](../../scripts/ReplayInventory.lean) in closure mode on
`tests.Audit` with the current source and incremental build manifest.
In the shared audit at `4025fad`, the 1,707 project modules include all 289 framework files then present,
all 279 application files and the framework entry point. Each resolved
object and its source agreed with the manifest. This checks import
coverage only. The separate [source audit](../../scripts/audit.py)
accepted the reports for 5,786 declarations including 930 framework
names, and checked 149 C++ proof scripts. The signature generator checks
4,616 names. These include 110 newly audited names and nine previously
audited scalar names missing from the old reference.

The [client](../../tests/LogicClients.lean) checks the new interfaces
before importing applications. The [examples](../../tests/LogicInterface.lean)
recover bounds for arbitrary scalar roles, reject an altered target
before trying its tactic plan and refute validity from a checked trial.
Thirteen new term checks exercise these distinctions.

* Eight check the scalar entry, its bounds, affine proposals, loop
  execution, mutable execution, prefix restoration and both empty
  paths. For example, the rank search uses the initial bounds. The
  loop proof must use well-founded induction and the actual choice
  rule. It cannot depend on the search procedure.
* Four check loads, frame transfer, cleanup and the concrete owner
  observation inside a nested scope. Using the previous getter in
  the last proof fails the check.
* One requires linked residual rows to use the linked statement,
  occurrence evidence and header linkage.

### Reproduce the dependency controls

From the repository root with the imported modules built, forbid one
exact declaration at a time using the same dependency walker. All eight
checks must report the named dependency. A different exception or a
successful walk fails the test. Exact names avoid rejecting a generated
auxiliary declaration merely because it shares a prefix.

```sh
set -eu
out=$(mktemp -d)
awk '/^\/-- Check the imported modules too\./ {exit} {print}' tests/LogicDependencies.lean > "$out/Controls.lean"
cat >> "$out/Controls.lean" <<'LEAN'
private def fails (r d : Name) : CoreM Unit := do
  let msg ← try
    audit "control" [r] [] [] (({} : NameSet).insert d)
    pure "accepted"
  catch err =>
    err.toMessageData.toString
  unless msg == s!"control depends on {d}" do
    throwError "unexpected result {msg}"
  IO.println s!"rejected {d}"

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  for (r,d) in [
      (``Framework.Buffer.Scalar.Pack.implement,``Framework.Buffer.Scalar.Pack.params),
      (``Framework.Buffer.Discovery.suggest,``Framework.Buffer.Discovery.Space.initialBounds),
      (``Framework.Buffer.Runs.discover,``To.choose),
      (``Framework.Buffer.Mutable.implement,``Framework.Buffer.Mutable.Body.finish),
      (``Framework.Buffer.Mutable.Nullable.call,``Framework.Buffer.Mutable.Nullable.empty),
      (``Framework.Automatic.Inside.deref,``Indexed.heap.transport),
      (``Applications.Owning.getInside,``Applications.Owning.nestedStable),
      (``Framework.Residual.linkedRows,``Framework.Residual.linkedStatement)] do fails r d
LEAN
lake env lean -j1 -DElab.async=false "$out/Controls.lean"
```

## Fixture review

From the project root run
`python3 -B scripts/framework_surface.py --fixtures-only --report "$out"`
with `out` set to a new report filename. This source check needs no
compiled project. It scans the existing five public tactic names,
`cpp_invoke` and `cpp_install` and records the positions of all
`cpp_` tokens in the selected source text. The separate term walk in
[the audit](../../scripts/framework_surface.py) still checks proof
dependencies and registrations.

Including the [isolated installations](../../tests/framework/invoke/isolated/README.md),
[return witnesses](../../tests/framework/discovery/witness/README.md),
[row diagnostics](../../tests/framework/discovery/explain.md),
and the [public law tests](../../tests/framework/invoke/search/README.md),
the scanner found 1,996 tokens in 433 selected files including 143
uses of the five public names. The [review list](../SurfaceFixtures.tsv)
pins 138 files that also contain machine terms, syntax, identifiers or
coordinates. In 126 files those terms belong to supporting material with
no public invocation. For the other 12 files the reader separates the
20 calls in selected declarations from surrounding material. Its report retains
1,970 category and line pairs in support and 17 within the selected
declarations. Nine support hits refer to the `invoke` module path in
quoted names and one to `Bounded.construct` in the Queue audit. The
B link expectation separately names block 14. The
isolated callers and links have no such hits. Two audits require the
execution theorem in the dependencies of the [return](../../tests/framework/discovery/ConcreteAudit.lean)
and [cell](../../tests/framework/discovery/CellAudit.lean) counterexamples.
Other reviewed files include the low-level callers and effect proofs for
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
with their own syntax, physical annotations or execution rules. The
[hidden stack client](../../tests/framework/finite-hidden/HiddenClient.lean),
[isolation tests](../../tests/framework/finite-hidden/StackIsolation.lean)
and [returned value control](../../tests/framework/plan/returned/ReturnControl.lean)
retain the operation pattern, synthetic blocks and residual positions.
The stack command appears in the token list outside the original five
names.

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

The first study traversed 10,747 declaration records in
those 109 modules and checked 24 new axiom reports. Five negative
controls prohibited a used library import, joint advance, mapped
steps, revalidation and target steps in turn. Each failed on the
expected dependency. These counts concern the added checks only.
The project entry points remain [the check script](../../scripts/check.sh)
and the [source version list](../../docs/LogicVersion.sha256).
