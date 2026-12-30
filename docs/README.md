# Theseus Documentation

This directory holds both user guides and internal research notes. Start with
the first two sections below; only dive into the deep dives or experiment logs
when you need a specific subsystem.

## 1. Start here

| Document | When to read it |
| --- | --- |
| [Query contracts](QueryContracts.md) | Generate a spec and proof for a count or binary search in your own CMake build, then check the semantic theorem. |
| [Agent workflow](AgentWorkflow.md) | Choose a property, recover from proof failures and check the result. |
| [Repairability](Repairability.md) | Prove no C++ patch inside a function can fix a bug, localize mandatory edit sites, and certify minimum channel bits. |
| [Invariant discovery](InvariantDiscovery.md) | Prove observation/operator impossibility, symbolic read-cost lower bounds, and learn loop invariants while `App.result` is open. |
| [Loop invariant diagnosis](InvariantDiagnosis.md) | Refute weak loop invariants on `count_equal` in Lean *before* proving the C++ program is correct. |
| [UTF-8 evaluation-order demo](../examples/interface/README.md) | Catch a C++20 argument-order bug missed by tests and see how Theseus distinguishes code bugs from weak proof rules. |
| [CLI & CMake workflow](Terminal.md) | Verify a function in your own CMake project (`init`, `inspect`, `generate`, `lock`, `session`, `verify`, `replay`). |
| [Standalone interpreter](Interpreter.md) | Run Theseus directly on a `.cpp` file (`--trace`, `--all`, `--allocations`) without writing Lean proofs. |

## 2. Core concepts and boundaries

| Document | What it explains |
| --- | --- |
| [C++20 feature coverage](../COVERAGE.md) | Which C++20 constructs are modeled, with examples and explicit exclusions. |
| [N4861 clause index](ClauseCoverage.md) | Theorems, tests and limits for specific integral and evaluation-order rules. |
| [Design & proof boundary](../DESIGN.md) | Operational semantics design choices, evaluation contexts, and what Lean checks. |
| [Trust & independent replay](Trust.md) | The standalone 20-module `core/` model, `theseus trust`, and reviewing a spec before loading proof code. |
| [Frontend translation](Frontend.md) | How Clang 22 ASTs are lowered into Theseus’s Lean representation. |
| [Proof interface diagnosis](ProofInterfaces.md) | Checking whether a failed proof is a C++ bug or an incomplete rule library (`scripts/theseus-interface`). |
| [Loop invariant refutation](InvariantDiagnosis.md) | Proving a candidate loop invariant is too weak without assuming or pre-proving program correctness (`cpp_check_invariant`). |

## 3. CLI and workflow reference

| Document | Topic |
| --- | --- |
| [Terminal API (v1)](TerminalAPI.md) | Complete CLI flags, JSON schemas, and interactive `theseus session` protocol. |
| [Compilation databases](CompilationDatabase.md) | Selecting build entries and configurations from `compile_commands.json`. |
| [Declaration selection](Selection.md) | Picking overloaded functions, templates, and checking lifetime changes. |
| [Worked proof repair](TerminalProof.md) | Tracing a C++ edit through a loop proof to a fresh replay. |
| [Counterexample playback](Playback.md) | Distinguishing an incomplete proof from a real counterexample. |
| [Contract audit](ContractAudit.md) | Using `theseus audit` to detect vacuous or contradictory hypotheses. |
| [Independent proof tasks](Tasks.md) | Splitting a large specification into independent closed sub-tasks. |
| [Troubleshooting](TerminalTroubleshooting.md) | Fixing missing inputs, stale locks, open goals, and build mismatches. |

## 4. Program logic and C++20 semantics deep dives

- **Iris-Lean program logic:** [Logic.md](Logic.md) (adequacy over all evaluation orders), [LogicTutorial.md](LogicTutorial.md), [LogicAudit.md](LogicAudit.md), [LogicSignatures.md](LogicSignatures.md).
- **Framework & modular verification:** [Capabilities.md](Capabilities.md), [Framework.md](Framework.md), [Tutorial.md](Tutorial.md) (header + client verification), [Verify.md](Verify.md), [Conditions.md](Conditions.md), [PublicClass.md](PublicClass.md), [Generic.md](Generic.md), [HeaderImport.md](HeaderImport.md).
- **C++20 language slices:**
  - [Evaluation.md](Evaluation.md) — scalar evaluation order and excluded behaviors
  - [Memory.md](Memory.md), [LocalInit.md](LocalInit.md), [DynamicStorage.md](DynamicStorage.md), [Renewal.md](Renewal.md) — storage, initialization, dynamic allocation, and object replacement
  - [Lifetime.md](Lifetime.md), [CoreLifetime.md](CoreLifetime.md), [Rollback.md](Rollback.md), [Ledger.md](Ledger.md) — object lifetimes, constructor rollback, and cleanup
  - [Float.md](Float.md) — binary32/binary64 finite floating-point semantics
  - [Modules.md](Modules.md) — C++20 named modules
  - [Concurrency.md](Concurrency.md), [ThreadMachine.md](ThreadMachine.md), [ProtectedCell.md](ProtectedCell.md), [ConcurrentFIFO.md](ConcurrentFIFO.md), [ConcurrentHistory.md](ConcurrentHistory.md), [Scoped.md](Scoped.md) — two-thread message passing and guarded shared state

## 5. Testing, case studies, and internal research notes

- **Development & CI checks:** [Development.md](Development.md) — build profiles (`core`, default SDK, full `Theseus`), test suites, and axiom/dependency audits.
- **Differential testing (Ephyra):** [fuzz/README.md](../fuzz/README.md), [DISAGREEMENTS.md](../DISAGREEMENTS.md), [Ephyra.md](Ephyra.md).
- **Library & data-structure case studies:** [Calendar.md](Calendar.md) (Boost.Date_Time & ring-span-lite), [Ring.md](Ring.md), [Circular.md](Circular.md), [QueueSteps.md](QueueSteps.md), [MiniVector.md](MiniVector.md), [Growth.md](Growth.md), [Tracked.md](Tracked.md), [ReverseSteps.md](ReverseSteps.md), [Search.md](Search.md), [UniqueSteps.md](UniqueSteps.md), [LibraryVerification.md](LibraryVerification.md), [LibraryProbes.md](LibraryProbes.md), [LibraryChecks.md](LibraryChecks.md), [LibraryReproduction.md](LibraryReproduction.md).
- **Benchmarking & internal development records:** `Framework*.md`, `LogicCounter.md`, `LogicFixtures.md`, `LogicLoop.md`, `LogicRestore.md`, `LogicTrial.md`, `FixtureProofs.md`, `Clients.md`, `HistoryClients.md`, `MiniCaller.md`, `LifetimeAudit.md`, `LifetimeSignatures.md`, `Stress.md`, `StressResults.md`. These record historical verification campaigns, cost measurements, and reproduction protocols.
