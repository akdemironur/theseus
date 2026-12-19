# Program logic audit

The [verification guide](Logic.md) lists the closed results and client
files. [LogicSignatures.md](LogicSignatures.md) records the types printed
by Lean. The [progress record](LogicProgress.md) identifies the baseline
failure, checks and tutorial versions.

## Reproduction

From the repository root run

```sh
lake build Iris
lake build
scripts/check.sh
sha256sum -c --quiet docs/LogicVersion.sha256
python3 scripts/logic_tutorial.py --clean
```

The ordinary check is deterministic. The optional differential fuzz suite
is separate. The isolated reproduction copies sources from the Lake package
checkouts and builds without build products or downloaded build caches.
The manifest covers the tutorial, public API, interpreter, frontend,
importer and pins. The [relocation record](LogicProgress.md#fixture-relocation)
explains the one translation digest updated after the final trial.
The [campaign](Ephyra.md) preserves that snapshot and records the
subsequent rule changes. Its opt-in clients use the same dependency
traversal and axiom allowlist in a separate [audit](../fuzz/ProofAudit.lean).
The three client directories are outside this snapshot. The
[archived metered-bill manifest](LogicVersion-Tariff.sha256) identifies
the earlier trial. Use the current manifest for the check above.

## What each check covers

1. **Iris and machine.** The [Lake pin](../lakefile.toml) and
   [manifest](../lake-manifest.json) select Iris-Lean revision
   `2875e0dfa76ed81e71d0df8cdd04973b96c711b1`, subdirectory `Iris`.
   That revision specifies the project's Lean 4.37.1 toolchain.
   It builds without compatibility patches. The WP indexes the original
   machine directly. `CoreLife.mem_outgoing` proves both directions of
   the local enumeration interface and the two walk projections are
   `observed` and `RollbackTrace.Walk.reaches`.
2. **Adequacy.** [WP.lean](../Theseus/Logic/WP.lean) allocates the initial
   map inside `closed_post`. `wp_walk` consumes an arbitrary finite walk,
   including every choice covered by the live clause. `adequacy` has no
   correctness assumptions about called functions. A closed application
   proves `VerifiedMain` after linking. The postcondition rules out all
   faults, including undefined behavior, unsupported operations and failed
   assertions. All positive applications reject modeled termination.
3. **Local rules.** [The Iris triples](../Theseus/Logic/Hoare.lean)
   quantify over the remaining continuation. [Composition](../Theseus/Logic/Composition.lean)
   handles sequencing and unwinding. [Ownership](../Theseus/Logic/Ownership.lean)
   connects exclusive fragments to physical loads and stores.
   [Audit.lean](../tests/Audit.lean) checks the fully framed types of
   `bump`, `bump_many` and `attempt` with arbitrary `R`.
   [CounterLink](../Theseus/Logic/CounterLink.lean) supplies the corresponding
   `Counter.advance_framed` theorem.
4. **Reference and loop.** [The fixture check](LogicFixtures.md) compares
   six translations twice and proves equality to fresh terms. One
   assignment body proof covers the three original call sites. The
   [symbolic loop](LogicLoop.md) uses `RefEffect` for its update, proves
   the iteration indexed by an arbitrary remaining count and retires
   the private count parameter. The client retains the original count
   permission over the call.
5. **RAII.** [The guard proof](LogicRestore.md) derives the two exits
   from constructor, destructor and bump contracts. `Guard.attempt_complete`
   applied to `Guard.attempt_machine` factors every completed call at
   the restored caller. The whole-program word has exactly one entry by
   `restore_exactly_once`. `Guard.attempt_prefix` distinguishes prefixes
   before entry, during cleanup and after the restored caller resumes,
   even when that caller never reaches a final outcome.
   `restore_only` follows from Iris adequacy for
   all six argument orders. Only `restore_exact` needs the two witnesses.
6. **Proof mode.** [LogicInterface](../tests/LogicInterface.lean) checks
   a visible range obligation, missing bound, alias rejection and failures
   to match the requested loop and initializer. [LogicClients](../tests/LogicClients.lean)
   compares a complete valid body proof with the same steps under a
   wrong function name. [Importer tests](../tests/logic_import.py)
   run the native CLI, module build and client proof with Python absent
   from their PATH. They cover the old generator header, CRLF input,
   escaped quotes and `0x` in a filename, a source-only change that
   preserves translated semantics, an edited declaration and a program
   with no local IDs. A separate path input checks both prefix and postfix
   increment and decrement, two consecutive calls and rejection of a
   stale precondition. The prefix return test checks the actual
   `return ++x;` translation using `cpp_return`.
7. **Independence.** Before the linked build the standard check elaborates
   [LoopClient](../Theseus/Logic/LoopClient.lean),
   [CounterClient](../Theseus/Logic/CounterClient.lean),
   [CounterMain](../Theseus/Logic/CounterMain.lean), reference and restore
   without the implementations. The same `many_spec` and `many_client`
   appear in both links. `advance_client` has no field layout, concrete
   predicate or method proof dependency. The two-object main proof
   uses checked layout evidence. The constructor arguments, call result
   and sum remain symbolic in those rules. A site supplies basic
   addressability and the predicate supplies the exact class header.
   Both methods use `Triple.inspect` on `Counter.representation`.
   The cleanup proof retires both field permissions and the result
   permission in lexical order.
8. **Independent programs.** [Three applications](LogicTrial.md) use
   the path importer and public import. The first identified an equality
   instance dependency in a witness recipe. The second checked the
   revised tutorial. After the independent review, a new verifier used
   the frozen rules for two rotations of a dial. Each application has
   its own representation predicate, symbolic implementation, open
   caller, link, closed proof, exclusion proof and existence proof.
   Every trial caller elaborates before its body proof is declared.

## Negative controls and dependency isolation

`exclusive` rejects two exclusive tokens for a block, regardless of
the claimed generations and values. The [witness module](../Theseus/Logic/Witnesses.lean)
changes the reference initializer to INT_MAX and preserves the callee.
The checked outcome is signed overflow in the addition. For
`order_fault_right.cpp` one legal execution returns 42 and another faults
on division by zero. [Results](../Theseus/Logic/Results.lean) applies
adequacy to those faults, refuting `VerifiedMain` for **all** result and
termination predicates. Both inputs stay model-only.

[LogicDependencies](../tests/LogicDependencies.lean) traverses types
and proof terms, opaque values, private helpers and constructors. It
checks module coverage, rejects implementation imports in the abstract
clients and verifies required dependencies in the links. It separates
witnesses and combined results from universal proofs. The audit tests
each closed positive proof separately for dependencies on reachability, outcomes, completed
walks or adequacy. It requires each assignment translation to depend
on the shared body proof, each witness to use its own input, and each
exact set to use its own witness and exclusion theorem. For each new
caller it requires the user predicate, frame rule, agreement and
`Source.Reads.kept`. The dial additionally requires `Source.Resume.call`.
Import checks exclude the six-program registry from the public API,
the symbolic loop and all independent trials. The checks reject
uses of the known bounded exploration and lifetime acceptance functions,
direct fixed-policy selection, and transitive use of an implementation
or fixture where a contract must suffice. They check the direct constants
of client terms separately from the machine facts used by public rules.
Manual inspection of the local step and induction arguments remains
necessary to recognize a newly written search algorithm.

[The source audit](../scripts/audit.py) scans proof files for placeholders
and disallowed declarations. It screens 23 user-facing proof scripts
for raw machine states, instruction representations, Clang identifiers,
source offsets and search functions. It also checks the imports of the
three independent clients. [The signature generator](../scripts/logic_signatures.py)
uses the audited declarations themselves. The check fails on a stale
signature document. The allowlist remains `propext`, `Classical.choice`
and `Quot.sound`.

## Findings from the second review

* The public import previously pulled in all six concrete translations.
  `GuardSpec`, `ManyInstance` and `ReferenceSteps` now isolate the
  fixture-specific declarations. Users of the old guard contract can
  import `Theseus.Logic.GuardSpec` explicitly.
* The old scalar call continuation accepted only a final sequence of
  declarations and a return. Its tactic discarded the proof of frame
  preservation. The `Main.call` and `Main.callFrame` continuations now
  require `Source.Resume`, tracking the same referent, generation,
  predicate and ghost map through later calls. Existing tactic scripts
  still elaborate. Direct users of those low-level rules can apply
  `Resume.finish` for a final return.
* A wrong-function test failed even for the correct name because the
  script left the body unproved. The remaining test checks the same
  complete script with both names. The loop and initializer tests also
  have successful controls.
* Counter previously obtained its header from the site alone and used
  concrete values inside the caller rules. The new method proofs depend
  on the predicate and the client proves the addition bound. The
  Restore guard predicate now accepts arbitrary root, reference and
  saved-member locations. Its destructor rule extracts the obligation.
  The handler uses the exception load supplied by the contract, and
  both exit calculations use symbolic checked arithmetic.
* A filename containing `0x` was mistaken for an unnormalized ID.
  Normalization now handles quoted tokens and retains the location.
* A single traversal from several roots could hide a missing dependency
  in one root. The per-proof checks above close this gap. Deliberate
  failures tested the import barrier, closed-outcome exclusion, a
  missing required dependency, direct machine use and bounded evaluation.

## Library audit

The [library index](LibraryVerification.md) maps C++ sources to open rules,
linked proofs, closed witnesses and results. The dependency test covers
every declaration of each module under the logic, library and trial
trees. It checks the import graph separately from proof dependencies.
The protected cell and FIFO clients must elaborate without their
implementations. Their universal proofs cannot use the executable
scheduler or its witness modules. The cleanup proof uses sequential
reachability to factor the suffix after join. Its caller proof is
independent of reachability and final-outcome witnesses.

The [report reader](../scripts/axiom_report.py) checks printed names
and the unchanged allowlist even when Lean wraps an axiom list.
The [reader controls](../tests/axiom_report.py) exercise truncation,
a wrong namespace, a missing declaration, a malformed report and an
unexpected axiom. The [generated audit](../fuzz/ProofAudit.lean)
uses the same Lean dependency traversal for each generated module.

## Trust boundary

The sequential conclusions concern the imported Lean programs,
the single-threaded machine and its observations. The separate
[concurrent WP](ThreadMachine.md) covers the two-worker fragment and
assumes the specified external primitive contracts. The kernel and the three
allowed logical axioms are trusted. Clang 22.1.2, the JSON translator,
the printed terms and ID renaming are trusted for source correspondence.
The source digest detects edits. It is not a frontend correctness proof.
The CLI runs only as a regression against predictions. The results
give no guarantee about native compilation, arbitrary ISO C++,
unrestricted concurrent programs or termination of all schedules.

## Limits of the evidence

The WP uses the actual complete machine state at each transition.
Spatial agreement applies at rule boundaries. A multi-step derivation
establishes the machine transitions and the resource transfer at its
endpoints. It does not enforce a per-instruction permission discipline
on every intermediate store. The count loop needs a canonical scalar
and room for a private parameter. The two-object main and the
`attempt` contract retain explicit layout conditions, detailed in
[LogicCounter](LogicCounter.md) and [LogicRestore](LogicRestore.md).
In particular, generalizing the guard predicate does not generalize
the four-slot caller required by `Guard.AttemptSpec`. The scalar
automation carries one framed local through calls on the same
referent. General call framing accepts any Iris assertion.

## Fresh kernel replay

After the build and the deterministic suite, the installed Lean kernel
successfully replayed `tests.Audit` and its transitive imports starting
from an empty environment. The explicit target avoids unrelated stale
objects that may exist in a development build. To repeat the replay
from the repository root, use a fresh temporary directory.

```sh
audit_dir=$(mktemp -d)
mkdir -p "$audit_dir/tests"
lake env lean -o "$audit_dir/tests/Audit.olean" tests/Audit.lean
LEAN_PATH="$audit_dir" LEAN_NUM_THREADS=2 lake env leanchecker --fresh -v tests.Audit
```

This rechecks the compiled declarations with the same kernel. The
independent source translations and the import and proof-term dependency
tests address separate questions.

For generated programs see [GeneratedReplay](GeneratedReplay.md). It keeps each case's modules isolated, checks their exact inventories, replays each against its imports and runs a separate fresh root for their common dependencies and one representative.
