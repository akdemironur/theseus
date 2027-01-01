# Reviewing a semantic contract

A successful `theseus trust --target NAME --expect-lock DIGEST` connects the current build and the exact locked Lean proposition to a checked proof. Supply the digest from an independent approval record. Anyone with write access can propose another lock. A digest alone establishes no identity or approval.

## Four separate questions

| Question | Evidence and limits |
|---|---|
| Did we translate the intended C++? | Review the [compilation database](CompilationDatabase.md), [selection](Selection.md), compiler and header receipts, and `Imported.lean`. The frontend translates a supported subset of Clang 22's AST. Clang, the translation and their correspondence with your actual build remain assumptions. |
| Does the model capture the behavior? | Review the frozen 20-module C++20 model. Its rules define steps, permitted orders, storage, exceptions and observations. It covers a subset of the language. The checker says nothing about optimizations or the binary. |
| Is the requirement strong enough? | Read the expanded `Spec.lean`. Check that calls are possible, including boundary and alias cases. Check the return, permitted changes, preserved storage, lifetime observations and termination. A trivially weak claim can still have a proof. |
| What did Lean accept? | Compare the external digest, statement, model identity and proof report. Trust the pinned Lean kernel, checker, toolchain and host. Treat Lean source as executable code and isolate untrusted projects. |

## Statement and proof

`theseus review --expect-lock DIGEST` rechecks the live selection and rebuilds the locked statement in isolation. It can succeed before a proof exists. A `semantic` statement reaches the selected `App.symbol`, `Theseus.Step` and `Theseus.Policy.all`. Its definitions stay within the application statement, model and permitted base modules. This is a dependency check. A reviewer must still inspect how those definitions are used.

For the [search example](../examples/pilots/lower_bound/Spec.lean), `Behavior.MustReach` requires finite arrival under every permitted choice. Getting stuck, faulting or diverging before the return fails it. The empty rollback observation constrains that segment up to the return. It does not establish an absence of every internal action or any property of the caller's continuation.

Proofs may use separation logic and tactics. `trust` requires the semantic profile, audits the exact theorem `App.result : App.Claim App.program`, and checks the required task dependencies. The [independent checker](../scripts/Trust.lean) checks declaration origins and the allowed axioms, follows the proof dependencies and replays them in an empty kernel environment. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A `library` profile can pass ordinary `verify` or `replay` yet fail `trust`.

## Independent replay

Live `trust` refreshes the selection and compiles the application from source in a clean work directory. It invokes the checker there with `--check` on those newly compiled objects. The checker independently traverses the actual theorem dependencies and replays them in an empty kernel. It does not run a second elaboration in this mode.

A standalone invocation on a bundle starts from its source files. It recompiles the reachable application imports into a new temporary directory, checks the locked statement and runs the same independent kernel replay. It needs the matching installed proof SDK for proof imports. It does not consult the live CLI report or refresh the CMake build. The statement-only `--review` stops before loading any proof. The CLI also checks the proof task graph during lock and statement review, including archived review.

From a source checkout, build the model independently of the proof SDK.

```sh
(cd core && lake build && lake env lean --run ../scripts/Trust.lean --model)
python3 -B tests/boundary.py core
```

The model uses only Lean's Init and Std. The test also pins the toolchain, checker and source bytes. For a saved bundle, set `case_dir` to its absolute directory, `sdk` to the matching installation and `REVIEWED_LOCK` to the separately recorded digest.

```sh
(
  cd "$sdk"
  export ELAN_TOOLCHAIN=$(cat lean-toolchain)
  export LEAN_PATH="$sdk/lib/lean"
  lean --run scripts/Trust.lean --review "$case_dir" "$REVIEWED_LOCK"
  lean --run scripts/Trust.lean "$case_dir" "$REVIEWED_LOCK"
)
```

The standalone check and `review --bundle DIRECTORY` concern archived inputs. They cannot refresh the current C++ build. The proof commands `verify`, `replay` and `trust` require a live selection even with `--bundle`. They refresh that selection against the supplied directory. A source edit, a failed proof and a checked counterexample are three distinct outcomes.
