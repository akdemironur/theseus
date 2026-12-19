# Guard comparison on the frozen bytes

After the usual project build, run from the repository root. Each
invocation prints its evidence directory. The validator independently
recovers the typed draws and regenerates all native imports.

```sh
CLANGXX=clang++-22 python3 fuzz/guard_comparison.py --frozen
python3 fuzz/guard_report.py --complete "$directory"
```

`--frozen --point 20261218:0` selects one row. The `--direct` mode
uses `EPHYRA_SEED`, `EPHYRA_TESTS` and optional `EPHYRA_REPLAY`.
Omit `--complete` when validating either a subset or fresh draws.

All 17 Guard rows retain the original translation unit including the
definitions before `main`. Import that common implementation once from
`case.cpp` using `--library`. Reuse the parameterized
`RecoverContracts`, `RecoverActivated`, `RecoverLifecycle` and
`RecoverProvider` proofs with imports routed to this declaration.
Each full native import checks definitional equality of the entire
program, including locations and generated identifiers, at linkage.
No selected row has a different body script.

Two separate open goals use the single `cpp_client` invocation for
the ordinary `VerifiedMain` contract and the singleton event with
both return alternatives. Count one automatic caller per accepted
row. The provider and the additional semantic path proof are assisted
and are accounted separately. The latter uses `CutThrough` to follow
all argument orders into an abstract path specification, and
`CutScope` to certify a segment up to resumption after the cleanup
queue. `CutApi` reads the continuation from the new import.
`LegacyData` is downstream of proof search. Only the launch
definitions of the contract, continuation and `GuardCut` enter
the final type check. This proves the original factorization for
every completed walk with a restored live borrow and released guard
storage on each exit. A separate witness module proves both outcomes.
The original omitted-outcome rejection and stale source and declaration
identity controls run for every case.

Each run retains native and model observations, specification and
source digests, Lean sources, object files, exact command lines and
stage times. Every case and the common provider undergo module and
term dependency checks followed by kernel replay. The validator checks
those records against regenerated sources, command shapes, digests,
object files, invocation surfaces and axiom reports. It never executes
saved commands. A new run performs the fresh kernel replay.
