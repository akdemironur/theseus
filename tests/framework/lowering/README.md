# Scalar for-loop certificate

From the repository root, use an already built project with the pinned
Lean toolchain, native importer, Framework.Algorithm, Framework.Binding
and Framework.SelectionMode. Choose a new output directory outside the
checkout.

```sh
python3 -I -B tests/framework/lowering/project.py "$out" --check
```

Add `--orders` to check [both directions and exact outcomes](orders.md)
through direct invocation. Omit both flags for generation and the native
freshness check only.
The full command uses one Lean worker. It compiles the focused modules
in the external directory and checks the exact list of replayed modules.
The three normalized inputs are pinned in the driver. See the
[C++20 clause cross-check](../../../verification/deterministic/lowering-clauses.md)
for the source control and expression rules. The ordinary importer and
its accepted syntax are unchanged.

## Input and trust

The two public headers are the complete source input. The driver pins
their SHA256 values, Ubuntu Clang 22.1.2 (1ubuntu1), C++20, the target,
include root, flags and normalized outputs. It records the raw Clang
typed JSON and its digest in each run. Raw Clang addresses and absolute
paths are local to a run. The durable keys in `nodes.json` use a
declaration owner and zero-based child slots, including the absent
condition-variable slot in a ForStmt. The included field occupies slot
one in Clang because of the implicit injected class name. Its native
record index is zero. The traversal numbers parameter and local IDs in
function order, then the field. A changed numbering has to pass the
independent native lookup and full body check again.

`project.py` is a **trusted projection** of this pinned dump. It
checks node kinds, operands, categories, result types, casts, source
points, declaration links and statement shapes. It emits a typed term
in `LowerTyped.lean` without reading the native program. The stock CLI
separately emits and revalidates `LowerSource.lean` with declaration
metadata. Lean takes these two files as inputs. It does not parse JSON,
validate Clang or prove that C++ text has the projected meaning. The
identity checks include both Lean files and the normalized node table.
For an existing run, check the recorded raw artifacts from the same
checkout and then compare the three normalized digests against
`NORMALIZED` in the versioned driver.

```sh
python3 -I -B - "$out" <<'PY'
import hashlib, json, pathlib, sys
out = pathlib.Path(sys.argv[1])
run = json.loads((out / "manifest.json").read_bytes())
for path, expected in run["inputs"].items():
    if hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() != expected:
        raise ValueError(path)
for name, row in run["files"].items():
    digest = hashlib.sha256((out / name).read_bytes()).hexdigest()
    if digest != row["sha256"]:
        raise ValueError(name)
    if name in ("LowerTyped.lean", "LowerSource.lean", "nodes.json"):
        print(name, digest)
PY
```

## Semantics and checked scope

The fragment has a signed int parameter or a reference to the included
SearchKey, optional outer int, scoped for initializer, comparison,
prefix increment, iteration int, conditional continue, optional +=,
conditional return and final return. The normalized input sorts
distinguish int lvalues, explicit LValueToRValue loads, int literals,
bool comparisons and discarded int lvalue updates. No arbitrary
statement or operator enters the typed machine. The source and target
share the Theseus memory, arithmetic, fault and outcome models.
`Lower.runCmd` schedules comparison operands in either order and
assignment operands right first. It uses its own pending control,
branch selection, exits, evaluation and location-tagged faults.
The audit excludes the target stepping relation, emitter, importer
and native program from the reference module's declaration dependencies.

The [invocation extension](entry.md) also proves binding for an evaluated
argument and includes the first instruction. The original simulation
begins at the selected function body after successful parameter binding. It requires an empty result stack and caller suffix,
and no pending class destructors in any scope. `callSum` and `callFind`
check actual parameter entry for the witness stores. `Move.clean`
preserves the cleanup restriction through local reservation, initialization,
updates and exits. Every live state has a successor for each order,
including any accounted faults. `Prefix.simulate` matches one Step under
policy all for every reference move. There is no stuttering. Prefix
cost is the exact number of transitions including administrative actions.
The image retains the complete memory, liveness, allocation count,
stack, pending controls and outcomes. The Ledger event word is empty.
`Certificate.safe` and `Certificate.partialPost` transfer universal safety
and partial result assertions from the selected target to this source.
These base statements are **one-way**. The [converse](orders.md)
adds a condition on equality at reachable scalar comparisons. A
separate prefix bound proves termination for five concrete invocations.
There is no general frontend or ISO conformance claim.

`Direct.lean` uses direct equality of the two selected definitions.
`Check.lean` requires checked scope, both orders, unique keyed reads,
exact Algorithm schema expansion, layout, local freshness, native
occurrences and agreement of two readers. The selection reader follows
the native declaration and load paths. The lowering reader follows
the projected initializer binder and typed load. Both resolve the
same induction variable in each loop. The audit checks the two
simulation theorem types for definitional equality and forbids
dependence on the other arm's answers.

## Witnesses and controls

On input two each loop skips index one and returns two. The snapshots
record the actual increment applications, including the one following
continue. The terminal stack value survives five scope exits on early
return. The table gives step counts after parameter binding.

| Function | Continue | Increment pending | Retest | Return | Normal completion |
| --- | ---: | ---: | ---: | ---: | ---: |
| for_sum, left first | 84 | 95 | 97 | 139 | 159 |
| for_find, right first | 74 | 85 | 87 | 123 | 143 |

An uninitialized SearchKey field produces a located indeterminate-read
fault at step 37 on both sides. The counterexample at the actual
for_find continue store shows that appending the increment to the body
and leaving a skip in the latch retests with one. The supported lowering
retests with two. The independent readers both reject each swapped owner.
Other controls reject a stale field, missing cast, missing order,
flattened loop scope, absent increment, a latch reached by a pending
return, and a replacement literal hiding the field fault. A projected
BreakStmt and a missing conversion are rejected before Lean generation
of those mutations.

The external run records compiler commands, exit status, per-stage
elapsed time, bytes, hashes, audit output and per-module kernel replay.
The focused development run used 4,117 bytes of typed Lean input, 20,193
bytes of native Lean input and 27,836 bytes of normalized node metadata.
The two-certificate Check module was 2,524 source bytes and 129,016
compiled bytes. The 16 focused modules took 10.29 seconds to compile
in total and 14.74 seconds to replay against imports in one run.
These measurements include both comparison arms and the controls.
They provide no performance decision or fresh transitive replay credit.
