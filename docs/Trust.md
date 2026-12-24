# Reviewing a semantic contract

Use `theseus trust` when the property you intend to publish must be independent
of changes to tactics, search, the interpreter and program logic. The command
requires a reviewed lock and returns a nonzero exit code on a boundary violation.

## Write the statement

In `Spec.lean`, express the property using the imported program, the selected
symbol, the model and your own specification. For a function that must return,
use `Theseus.Behavior.MustReach`. The following is the execution clause of a
contract whose other clauses specify the arguments, output and memory frame.

```lean
Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
  (.live k (boolean b :: vs) out) (fun x y => RollbackTrace.observe x y = [])
```

Import `Theseus.Behavior` and, for this observation, `Theseus.RollbackTrace`.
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
An old lock with no boundary data needs an explicit `lock --revision`. Use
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
  Structural checks cannot
  establish that a formula is nonvacuous or expresses the desired guarantee.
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
