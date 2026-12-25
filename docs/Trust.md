# Reviewing a semantic contract

When someone hands you a verified C++ proof, what do you actually have to
trust? `theseus trust` enforces a strict boundary so that the **statement** of
a verified property depends only on the small C++20 operational semantics
(`core/`), never on proof automation, tactics, the interpreter, or Iris.

| You must review / trust | You do NOT have to trust |
| --- | --- |
| Your specification (`Spec.lean`) captures the intended behavior | Proof tactics, search engines, or Iris automation used inside `Proof.lean` |
| Clang 22 + Theseus’s frontend translation into `Imported.lean` | The executable interpreter (`Theseus.Run`) when using `Theseus.Behavior` |
| The 20-module C++20 model in `core/` (builds with zero external packages) | Unreviewed edits — `theseus trust` requires a reviewed lock and exits nonzero on any boundary violation |

## Build the model in isolation

From a source checkout, use the pinned Lean toolchain and `sha256sum`.
The package in `core/` reads the same Lean files as the SDK and has no
external Lake dependencies. It has its own build directory.

```bash
cd core
lake build
lake env lean --run ../scripts/Trust.lean --model
```

`--model` checks every transitive import of `Theseus.Behavior` against the
reviewed list. Each Theseus module must contribute a declaration reachable
from `Behavior.MustReach` or `RollbackTrace.observe`. The only external
modules allowed are from Lean's `Init` and `Std`. Along with the module names
and digest, `declarations` counts all loaded Theseus declarations, including
Lean-generated ones. `reachable` counts the subset used by those two roots.
A contract's statement report starts from its own program and claim.

| Layer | Entry point | Responsibility |
|---|---|---|
| C++ conversion | `Theseus.Frontend.Project` | Select a declaration and translate the configured Clang AST to a program. |
| Model | `Theseus.Behavior` | Define the machine, permitted steps, observations and all-run properties. |
| Proof | `Theseus.Logic.SegmentSound` | Prove that a segment implies the execution property. |
| SDK | `Theseus.SDK` | Collect the public proof libraries for installation. |

## Where the model ends

The 20 model modules define all the cases of `Step`, including exceptions,
class replacement and concurrent publication. A scalar contract sees the
same relation as a contract about object lifetimes. The split keeps each
relation together with the operations its rules call directly. The executable
checks and their correspondence proofs can be imported separately.
Of the former 40 model modules, 12 remain in the model. The other 28 now
sit on the proof or interpreter side. Eight new modules hold the rules
that the execution model needs from those files.

| Subject | Model modules | Examples of proof or interpreter imports |
|---|---|---|
| Program and values | `Syntax`, `Float`, `Memory`, `Operators` | `FloatLaws`, `MemoryOps`, `MemoryLaws` |
| Storage and subobjects | `ObjectStorage`, `MemberReentry` | `ClassStorage`, `ClassShape`, `NestedSlot`, `TreeTransition`, `LocalTarget`, `ClassTarget`, `ScalarTarget` |
| Replacement | `ObjectReplacement` | `Replacement`, `Placement`, `ClassPlacement` |
| Control and calls | `Control`, `Dispatch`, `Scalar`, `Evaluation` | `ControlSteps`, `ScalarFragment`, `ScalarChoices`, `ScalarMachine`, `CallChains` |
| Ordering | `Sequencing` | `Shuffles`, `Partition`, `GuardOrder` |
| Construction | `Initialization`, `Unions` | `Aggregate`, `DefaultDeclaration`, `ArrayDeclaration`, `NewArray`, `UnionData` |
| Cleanup and exceptions | `Cleanup`, `Unwinding` | `Extension`, `MemberCleanup`, `Rollback`, `Exceptions`, `ExceptionSearch` |
| Message passing | `Publication` | `Concurrency` |
| Execution properties | `Semantics`, `RollbackTrace`, `Behavior` | `SemanticLaws`, `PlacementUnwind`, `ScalarPrefix`, `Logic.SegmentSound` |

For example, `Step` refers to `Scalar.Ready` and `MP.Permitted`. The
interpreter uses `Scalar.choices` and `MP.eval` and proves the correspondence.
Importing a helper in a proof does not enlarge the statement. Using that
helper in the claim selects the `library` profile, even if its namespace
also contains model definitions.

The default SDK includes the rules used in program proofs. For example,
`MemoryRules` supplies scalar initialization and frame lemmas,
`ClassSlots` contains the slot properties needed by construction, and
`CallStages` implements argument scheduling. Additional properties of these
operations live in `MemoryLaws`, `ClassStorage` and `CallChains`. For
instance, `chain_projection` recovers each argument’s own ordered stages
from any permitted interleaving. These theorems and their supporting
definitions are available through `import Theseus.ModelLaws` in the
[extended SDK](Terminal.md#include-standalone-model-theorems). The full
build and axiom audit include both sets. Neither installation changes
the import closure of `Theseus.Behavior`.

Existing proofs may need an explicit import from the last column. For
`FP.pack`, `FP.Category` and `FP.classify`, import `Theseus.FloatLaws`.
The interpreter imports storage operations from `Theseus.MemoryOps`. Proofs
that connect those operations to the model import `Theseus.MemoryLaws`.
For `RollbackTrace.Walk.trans`, import `Theseus.SemanticLaws`. For
`Behavior.exists_run`, import `Theseus.Logic.SegmentSound`. Review the
change in model identity before revising an existing lock.

## Review a statement and replay its proof

For an existing contract, set `target` to its absolute verification directory
and `reviewed_digest` to the digest recorded by the reviewer. From `core/` run

```bash
lake env lean --run ../scripts/Trust.lean --review "$target" "$reviewed_digest"
```

This rebuilds `Imported`, `Spec` and their imports. It checks the source and
object identities, the selected symbol and the statement boundary. The
result is marked `statement-only`. It makes no assertion that the claim is
true. A spec that imports additional packages needs those packages to
elaborate. Keep proof automation in the proof modules.

For a proof using the argument and many-step rules, stay in `core/` and
build just those additional proof dependencies before replay.

```bash
lake build Theseus.Logic.SegmentSound Theseus.Logic.Arguments Theseus.Logic.ManyRules
lake env lean --run ../scripts/Trust.lean "$target" "$reviewed_digest"
```

## Write the statement

In `Spec.lean`, express the property using the imported program, the selected
symbol, the model and your own specification. For a function that must return,
use `Theseus.Behavior.MustReach`. The following is the execution clause of a
contract whose other clauses specify the arguments, output and memory frame.

```lean
Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
  (.live k (boolean b :: vs) out) (fun x y => RollbackTrace.observe x y = [])
```

Import `Theseus.Behavior`. It includes `Theseus.RollbackTrace`.
The optional last argument defaults to allowing every transition. A run follows
`Step p .all` and repeats its last state when no successor is available. There
must be a run. Every run must reach the designated return state after finitely
many real steps, each satisfying the transition predicate. An earlier fault,
an infinite detour and a stuck state short of the return all fail the property.
The caller may continue after the cut. Empty lifetime observations concern
owned member adoption and named destructor entry. Frame preservation still
requires its own clause.

In `Proof.lean`, import `Theseus.Logic.SegmentSound`. At this goal use
`apply Theseus.Logic.To.sound` and prove the familiar `To` judgement.
`Theseus.Logic.Segment.sound` also supports transition predicates inferred
from a nonempty event trace. The kernel checks the bridge including progress.
Proof-only dependencies can include the interpreter, tactics and libraries.

## Lock and check

```bash
theseus lock --target validator --json
theseus trust --target validator --expect-lock "$reviewed_digest" --json
```

Review the generated program, selection, compilation flags, definitions in
the specification and the model before recording the returned `lock` digest
outside the project. The digest is over Lean's compact JSON serialization.
For a semantic claim the lock pins the translator executable, Lean,
`leanchecker` and the independent checker by content. The model, imported
program and spec are pinned separately. Proof libraries can change between
runs. Each final check still fingerprints the entire installation before and
after the run and reports that digest as `installation`. Any change during
verification fails the check. Library contracts still pin the full installation.
For older semantic locks that pinned the whole installation, or locks without
boundary data, review the diff and run `lock --revision` explicitly. Use
`lock --update-source` only when the translation or build is the only change.
Neither replay nor trust updates a lock. Passing `--expect-lock` to `trust`,
`verify` or `replay` also detects a replacement of the entire local agreement.

* `boundary` reports the statement. The checker walks the types, definitions,
  opaque values and inductive families reached from `App.Claim` and
  `App.program`, without traversing theorem proof terms. It uses the module
  that defined each declaration. Importing a tactic alone adds no dependency.
* The `semantic` profile admits only `Imported`, `Spec`, Lean's `Init` and
  `Std`, and the explicit model modules in `scripts/Trust.lean`. The lock
  records the module list, a digest of the model objects, the Lean revision,
  the compiled program and spec, and the existing source and tool identities.
  The claim must reference `App.symbol`, `Step` and `Policy.all`. This check
  stops before expanding the constructors of `Step` and `Policy`, so a fixed
  policy alone cannot satisfy it. Inspect `outside` and `missing` on failure.
  Structural checks cannot establish that a formula is nonvacuous or expresses
  the desired guarantee.
* `trust.proof` includes the theorem's transitive proof dependencies and actual
  axioms. Module lists omit `Init` and `Std`. The checker audits the exact type
  and origins of the result, follows theorem bodies, checks the axiom allowlist
  and replays this closure into an empty Lean kernel environment. It verifies
  the resulting theorem and quotient primitives. The only allowed axioms are
  `propext`, `Classical.choice` and `Quot.sound`.
* For semantic contracts `verify`, `replay` and `trust` all perform that check
  in addition to fresh source translation, the whole-project audit and
  `leanchecker`. Existing contracts that state a property in library terms
  retain the `library` profile. Ordinary verification can prove those exact
  propositions, but `trust` rejects them. Require `trust` in CI when publishing
  a semantic guarantee.

## Replay without the Theseus executable

From a built checkout with the pinned toolchain, run the following command.

```bash
lake env lean --run scripts/Trust.lean /path/to/verification/validator "$reviewed_digest"
```

In an installed SDK, run from its root with
`LEAN_PATH="$PWD/lib/lean" lean --run scripts/Trust.lean TARGET_DIRECTORY DIGEST`.
The script imports Lean alone. It checks the supplied digest, recompiles the
approved translation, spec and proof dependencies in a temporary directory,
checks the compiled identities and performs the same empty-kernel replay.
Its scope is the approved Lean program and the theorem it depends on.
It does not consult the CLI's output, regenerate the C++ translation or audit
unrelated project files. Use the CLI to check correspondence to today's C++
and the full project.

The source-level conclusion relies on the selected build, Clang and the
conversion to `Program`, plus the fidelity of the model and the chosen
specification. Lean checks derivability. The reviewer still relies on the
Lean kernel, the checker and digest comparison, and a reliable toolchain
and host. Build only trusted projects. Elaboration can execute metaprograms.
This procedure makes no statement about the compiled C++ binary.
