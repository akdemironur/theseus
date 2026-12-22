# Independent proof tasks in the terminal

A task is a **closed Lean proposition** from the public specification. An author can rely on missing results as explicit hypotheses, check their own theorem in a fresh process, and return just source. Only `theseus verify` or `theseus replay` can certify the complete parent against current C++. An isolated task or a successful composition alone has no such status.

The following examples need the installed SDK, Clang 22, Ninja and CMake. They use the same compilation database selection, lock, Lean and kernel checks as the [terminal workflow](Terminal.md). Run each block in the same Bash shell. All changes are confined to disposable application directories. These scripted exercises use supplied proofs and measure no author productivity.

## From a provider to an independent client

This [application](../examples/terminal/tasks/stamp/) stamps 6 over three middle cells. The two untouched ends contribute 11 and 13. It selects `main()` so the import includes both the real call and its sole callee in `stamp.hpp`. Theseus obtains the actual key from that unique library prefix. The public claim includes the exact link, universal range contract instantiated for this program, a safe main, adequacy and the equivalence between reachability and normal return 42.

```sh
sdk=$(cd "$(dirname "$(command -v theseus)")/.." && pwd -P)
lab=$(mktemp -d)
src="$sdk/examples/terminal/tasks/stamp"
mkdir "$lab/stamp"
cd "$lab/stamp"
cp "$src"/{CMakeLists.txt,main.cpp,stamp.hpp} .
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus init
theseus inspect --function 'main()' --target stamp
theseus generate
v=verification/stamp
cp "$src"/{Spec.lean,Proof.lean,tasks.json} "$v/"
theseus lock
theseus task graph --json
```

Review [Spec.lean](../examples/terminal/tasks/stamp/Spec.lean) before locking. The claim requires an allocated, owned slice of signed 32-bit length, two available parameter slots, and memory-preserving argument evaluations. It covers every modeled argument order, clean return, restoration of the slice at the same generation, and the unrelated caller frame. The caller does not need the loop invariant. A length-only result permits leaving the middle unchanged and hence a sum of 38. `App.Audit.insufficient` checks this countermodel to the proposed law. `App.Audit.enough` checks the desired sample. The actual proof uses the stronger `API.stamp` law returning the exact list of sixes. The execution witness is separate from the open client and provider proofs.

Check the consumer first. A detached author gets the exported directory and the installed tools. The task contains a deliberately unfinished theorem, public specification, manifest and generated source, with no sibling proof, object or private proof state. In this demonstration, copying [TaskClient.lean](../examples/terminal/tasks/stamp/TaskClient.lean) simulates the author filling in that one file.

```sh
theseus task export Client --out "$lab/client" --json
cp "$src/TaskClient.lean" "$lab/client/"
(cd "$lab" && theseus task worker "$lab/client" --json)
theseus task check Client --from "$lab/client" --json
theseus task graph --json
```

The response is `conditional`. Its `nodes.Client.open` contains Provider, Representation and Store. The theorem is `Answers.Client : App.Provider → App.Client`. The proof of `consume` quantifies over all programs satisfying the entry equality and public API. No provider module exists yet. The detached command assumes trusted project Lean code just as a local build does. Never execute an unreviewed bundle.

The provider requests the still missing update equation and representation law as parameters. Check it first, then deliver the helper and representation proofs in reverse dependency order.

```sh
cp "$src/TaskProvider.lean" "$v/"
theseus task check Provider --json
cp "$src/TaskStore.lean" "$v/"
theseus task check Store --json
cp "$src/TaskRepresentation.lean" "$v/"
theseus task check Representation --json
theseus task compose --json
theseus verify
```

The [provider](../examples/terminal/tasks/stamp/TaskProvider.lean) uses the existing countdown and VC rules. At the write in `stamp.hpp:6`, the resource contains the prior suffix image with cell j set to 6 and two slots. A law for 7 cannot restore the requested image. To reproduce this as a real rejection, run the following in the disposable project.

```sh
sed -i 's/exact update xs j bound/exact (suffix 7).step xs j bound/' "$v/TaskProvider.lean"
theseus task check Provider --json
```

Read the Lean diagnostic under `diagnostics.TaskProvider`. This proves a failed proof attempt. It does not demonstrate an invalid C++ store. Restore just the step and recheck. The independent client source stays in place.

```sh
cp "$src/TaskProvider.lean" "$v/"
theseus task check Provider
theseus task compose
theseus replay
```

To revise the implementation while keeping the claim fixed, change the literal to an addition. The first check reports stale input. `generate` without `--apply` also displays the proposed diff.

```sh
sed -i 's/= 6;/= 5 + 1;/' stamp.hpp
theseus verify
theseus generate --apply
theseus task graph --json
theseus lock --update-source
theseus task compose
```

Review the changed input hashes in the composition diff before accepting. The public client proof is reused as source, re-elaborated with the new link, and independently replayed. No receipt authorizes skipping any final checks.

```sh
theseus task compose --replace
cmp "$src/TaskClient.lean" "$v/TaskClient.lean"
theseus replay
```

Now replace `5 + 1` by 7 and repeat the refresh. The provider cannot re-establish the same store law. Keep the target, reject the changed implementation and restore the original source.

```sh
sed -i 's/= 5 + 1;/= 7;/' stamp.hpp
theseus generate --apply
theseus lock --update-source
theseus task compose
theseus task compose --replace
theseus verify
cp "$src/stamp.hpp" .
theseus generate --apply
theseus lock --update-source
theseus task compose --replace
theseus replay
```

## A single Dutch flag loop with independent branches

The [public predicate](../examples/terminal/tasks/flag/Spec.lean) fixes the partition zones, permutation, signed length, legal values 0 through 2, write region, six private slots and decreasing `hi - mid`. The parent reconstructs each actual read and store against the current program, checks successor states, bounds, initialization, rank, exit and resources. A shared exchange theorem implies permutation even when the two indices coincide. `App.Audit.loses` checks why sortedness by itself permits data loss on the input [2,1].

```sh
src="$sdk/examples/terminal/tasks/flag"
mkdir "$lab/flag"
cd "$lab/flag"
cp "$src"/{CMakeLists.txt,flag.cpp} .
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus init
theseus inspect --function 'dutch_flag(int*, int)' --target flag
theseus generate
v=verification/flag
cp "$src"/{Spec.lean,Proof.lean,tasks.json} "$v/"
theseus lock
theseus task export Red --out "$lab/old"
cp "$src/TaskRed.lean" "$lab/old/"
theseus task worker "$lab/old"
cp "$src"/{TaskExchange.lean,TaskWhite.lean,TaskBlue.lean} "$v/"
theseus task compose --json
```

Composition lists Red as missing. The old Red result is conditional on Exchange. Propose a redundant, independently implied upper bound at every loop head and inspect its effect. The old submission must be refused even though the same proof text might work.

```sh
sed -i 's/lo ≤ mid ∧ mid ≤ hi/lo ≤ hi ∧ lo ≤ mid ∧ mid ≤ hi/' "$v/Spec.lean"
theseus task diff "$lab/old" --json
theseus task check Red --from "$lab/old" --json
theseus lock
```

Review the additional hypothesis and new conclusion in all three preservation obligations. Now explicitly adopt the new version and recheck all evidence.

```sh
theseus lock --revision
theseus task export Red --out "$lab/red"
cp "$src/TaskRed.lean" "$lab/red/"
theseus task check Red --from "$lab/red"
theseus task compose
theseus verify --json
theseus goals --json
```

In the two checkpoints before `flag.cpp:9`, local `s` stores the array, lo, mid, hi and temporary in that order. The normalized facts include the current length equality and permutation. Each context has `slice c s.fst, slots 6` and the red branch guard. The two alternatives have `coincident` asserting equality of lo and mid or its negation.

Inspect each handle with `theseus explain ID --json`. The two checkpoints marked `@13 after` are author-mapped positions after both stores and both increments. Read the end of `goal.target`. The successor must account for six slots and its array must equal `(a.set lo (cell a mid)).set mid (cell a lo)`. Both cell reads refer to the original array. The proof uses the actual inferred execution steps, then instantiates the same exchange law on both paths. Changing only the first `a[mid] = tmp;` to `a[mid] = a[lo];` loses the saved value. After regeneration, the pure exchange theorem still holds, but the parent can no longer match the actual stores to the proved successor. A successful task composition cannot certify that program.

## Task document and trust boundary

The version 1 [manifest](../examples/terminal/tasks/flag/tasks.json) maps a capitalized task name N to a mandatory ordered `needs` array and a source description `site`. The corresponding `App.N : Prop` belongs in `Spec.lean`. Use ordinary Lean quantifiers for universes, implicit and instance binders, hypotheses and local definitions. Fix any shared invariant or witness there before splitting. Resource reasoning belongs in Lean. Optional `exclusive` labels conservatively reject duplicate claims, even if some additional argument might justify them. A shared unknown must stay coupled. This protocol does not automatically abstract open metavariables or prove disjointness from distinct strings.

Write the outer theorem type with the exact public names. For example, a request with `needs = ["Representation","Store"]` requires

```text
Answers.Provider : App.Representation → App.Store → App.Provider
```

Lean checks the origin of all three propositions in `Spec` and the explicit arrows in declaration order. A worker cannot create a missing premise by defining it in an answer. Replacing a named proposition with a different declaration is rejected even when the two definitions currently reduce to the same formula. This keeps their identities distinct if one changes later. Each node's `open` list names all unresolved predecessors. Follow their `needs` arrays to trace each edge.

* `theseus task export N --out NEW` records the request type, source site, role constraints, dependency names, allowed axioms, public input hashes and import revision. Start with a new directory. The command first elaborates the requested proposition and prints its definitions in `question.json`. The draft ends in `skip`. `theseus task worker NEW` is independent of the parent checkout. It checks the submitted source against the bundled public inputs.
* `theseus task check N [--from NEW [--replace]]` rechecks the exact expected signature in the current project before accepting a returned source. Alternate proofs compete for a single file. The first attempt to replace different text returns a diff. `--replace` explicitly accepts a checked replacement. A rejected alternative keeps the previous source and receipt unchanged. The top-level status describes the submission, while `nodes` describes the current project. Results never import another answer. A changed request needs a fresh export.
* `theseus task graph` reports missing, unchecked, conditional, closed, stale or rejected nodes and their transitive open prerequisites. The local `.tasks/` receipts are editable feedback metadata. They include a local SDK fingerprint, public inputs and answer digest. A different SDK location or artifact timestamp can make a receipt stale. Check or compose again to refresh it. `theseus task diff OLD` compares the old public sources and graph with the current ones. Review these diffs as changes to hypotheses and obligations even if names stay the same.
* `theseus task compose [--replace]` orders the DAG by dependency depth and name, checks every submitted module, assembles typed applications in machine-owned `Tasks.lean` and independently replays the modules. A missing sibling, cycle, unknown field, mismatched type, forbidden dependency or unapproved assumption fails closed. The optional `uses` and `forbid` fields apply to transitive proof dependencies. The examples use these to separate provider, client and execution witness.
* Commit `tasks.json`, `Spec.lean`, `TaskN.lean` sources and `Proof.lean`. Regenerate `Tasks.lean` by composition when moving the project. Keep `.tasks/` private. The parent theorem `App.result : App.Claim App.program` must depend on every checked answer and assembled result. Only final verification checks closure against the locked parent and fresh source import. Reproduction uses ordinary Lean processes with the same trusted tools and three permitted axioms, propext, Classical.choice and Quot.sound.

For the development regression including negative controls, run `python3 tests/terminal/tasks.py "$sdk"` from a checkout. The regression drives only installed commands in fresh external applications. The examples above need no Python.
