# Prove a query in a CMake project

Start with an [installed SDK](Terminal.md#build-the-sdk-once) and a
[Clang 22 compilation database](CompilationDatabase.md). You can try this
without modifying an application. Copy the two input files from
[search](../examples/terminal/search) to a fresh directory and run the
following commands there.

```sh
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
theseus start --target hits --tu search.cpp --function count_equal --contract count-equal --json
theseus check --target hits --json
```

Check the returned `contract`. Its `parameters` and `roles` follow declaration
order. Read `verification/hits/Spec.lean` and compare its `allowed`,
`objective`, `liveInput`, `preservesCaller` and `Claim` with the requirement.
For this example the author requests `xs.count key` for any order, including
the empty list. The private slot count is five. The source determines the
layout and cost. The chosen contract determines the meaning of the result.

For a dry run add `--preview` to `start`. It returns both Lean files
as strings and leaves the project unchanged. Use a new target name for
`start`. If you already ran `init` and `inspect` for this target, run
`theseus generate --target hits --contract count-equal --json` instead.
Omit `--contract` to start a [manual draft](Terminal.md#quickstart).

After reviewing the spec, model and selected source, run

```sh
theseus lock --target hits --json
# Save the reviewed lock digest separately. Substitute it for DIGEST here.
theseus trust --target hits --expect-lock DIGEST --json
```

Require `status: verified`, `boundary.profile: semantic` and
`trust.replay: empty-kernel`. A successful `check` is local feedback.
The lock freezes the statement. Only the final command above checks
the proof independently against the supplied digest. See the
[trust boundary](Trust.md) for translation and toolchain assumptions.

## Pick the intended result

| Contract | Return value | Input order |
| --- | --- | --- |
| `count-equal` | Number of elements equal to the key | Any |
| `count-ne` | Number different from the key | Any |
| `count-lt`, `count-le` | Number below or at most the key, respectively | Any |
| `count-gt`, `count-ge` | Number above or at least the key, respectively | Any |
| `lower-bound` | First index with value ≥ key, or length | Nondecreasing |
| `upper-bound` | First index with value > key, or length | Nondecreasing |

On `[2, 4, 4, 8]` with key 4, the two searches return 1 and 3.
On sorted inputs, `count-lt` and `lower-bound` always return the same
number. Choosing `lower-bound` restricts the guarantee to sorted inputs.

## What the theorem says

For every admitted integer slice, key, runtime memory with a valid base
block index, space for the private slots and matching modeled arguments,
all modeled executions from invocation must return the requested signed
integer. Caller scopes and all prior blocks are preserved, each private
slot is retired and the segment has no rollback observations. An empty
slice needs no live cell. The statement starts after argument evaluation.
It concerns the imported definition in the C++ model. It makes no claim
about the compiled binary. `App.nonempty` witnesses the list/key predicate
alone, as described in [contract audit](ContractAudit.md).

The public statement imports the translated program and the execution
model. Proof automation lives in `Proof.lean`. The read-only planner traces the
initial upper bound back to one integer argument, uses the other as key
and locates the pointer by type. It proposes an invariant and ranking
function. Lean must prove the entry, progress, each branch and exit.
The proof then converts the resulting segment into `Behavior.MustReach`.

## Agent recovery

- Use an `int` return, one `const int*` and two by-value `int` parameters
  in any order. The planner targets a strict variable comparison in
  a single `while` loop, integer locals and a final returned local.
  For `unsupported`, inspect the reason and use plain `generate` for a
  manual proof when the shape is outside this fragment.
- A new target gets an editable pair. Identical reruns return
  `created: []`. A partial or modified pair yields `conflict`. Keep
  editing it or choose another target. To refresh a changed translation,
  review the diff and run `generate --apply` separately.
- On a failed proof, read `diagnostics` and the proposed invariant and
  script in `proposals` from `check --json`. The planner can fail on
  correct programs. Keep the reviewed claim fixed while debugging.
  An open obligation alone establishes no counterexample.
