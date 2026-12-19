# Generated effectful while proofs

This explicit Ephyra driver uses the locked `proofs` example and the ordinary
Lean build. Each selected point draws both Search and IntList. The generated
headers move declarations and expressions, change local spellings and vary
loop braces or line breaks. The search call uses a cursor even on raw draws,
where a second query also checks pointer agreement. The clients vary the
range, element type, list reuse and reverse count.

For each point the driver predicts first match and last live list result
before execution. Search uses bounded ordered endpoints in the same live
array. Lists use distinct objects and output, signed values within range
and successful allocations. Reclamation compares node identity and order
and requires zero live allocations at the end. Every case is eligible for
the four GCC and Clang observations at O0 and O2. Fixed execution and
complete coalesced exploration must agree.

The generated files instantiate the proof scripts from
`tests/framework/WhileSearch.lean` and `WhileDrain.lean`. The relocated
search definitions are checked for all four selections, then the selected
cursor supplies the concrete operation dictionary. Both traversal proofs
retain symbolic initial states, footprint, rank, resulting memory and exact
cost under the fixture preconditions. The independent entry witnesses prove
`OutcomeOf` and the link checks connect both generated images to the probes.
These are assisted loop proofs, with no automatic caller or universal
whole-program claim. The dependency audit requires `VC.Plan.run`, actual
statement steps and both sets of operation laws. It excludes previous
traversals, stale library imports and bounded-execution substitutes.

Per pair, check all 32 labels, classes and generated source spans. Initial
automation closes 6 and the scripts supply 26. Omitting the rank proof
must leave exactly the cursor decrease at the moved increment. Named replay
must recover the same residual, then the repaired proof must check.
The two negative transcripts are retained separately.

From the repository root after the ordinary build, run for example

```sh
cargo build --locked --manifest-path fuzz/Cargo.toml --example proofs
export CXX=g++ CLANGXX=clang++-22 LEAN_NUM_THREADS=1
export EPHYRA_SEED=84025103 EPHYRA_TESTS=1 EPHYRA_REPLAY=84025101:0
python3 -B fuzz/while_vcs.py --output /tmp/while-proof
python3 -B fuzz/while_vcs.py --report /tmp/while-proof
python3 -B fuzz/test_while_vcs.py /tmp/while-proof
```

Use a new output and regression directory on each run. The report regenerates
both streams with the supplied settings and rechecks the stored inputs,
proof scripts, artifacts, command transcripts, controls, observations and
ledger. It does not rerun the kernel. Serial acceptance additionally replays
the ten positive modules in each pair through `leanchecker`. The existing
generated counted-loop campaign exercises a different proof interface.
