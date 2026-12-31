# Compose two proof tasks

The [flag specification](../examples/pilots/dutch_flag/Spec.lean.in) requires ordered output and a permutation. A program that returns zeros for [2,1] satisfies only the first part. The [manifest](../examples/pilots/dutch_flag/tasks.json) factors out two facts about swapping elements. Both are definitions in the specification. Neither becomes an extra hypothesis of the public claim.

* [Exchange](../examples/pilots/dutch_flag/TaskExchange.lean) proves a swap preserves the multiset even if both indices coincide.
* [Preserve](../examples/pilots/dutch_flag/TaskPreserve.lean) proves `Answers.Preserve : App.Exchange → App.Preserve`. It uses the first fact to recover the input permutation and bounds.

Set `sdk` to the installed directory. Run the complete exercise in a fresh location.

```sh
lab=$(mktemp -d)
python3 -B "$sdk/examples/pilots/run.py" dutch_flag "$lab/checks"
cd "$lab/checks/dutch_flag/original/pilots/dutch_flag"
"$sdk/bin/theseus" task graph --target dutch_flag --json
```

For a new project, lock the full spec and manifest together. Export a named question with `theseus task export Exchange --out NEW`. The worker fills in its answer and runs `theseus task worker NEW`. Only source and public inputs cross the boundary. The parent uses `theseus task check Exchange --from NEW` to recheck the signature. Repeat for Preserve. Run `theseus task compose` to check dependencies and generate `Tasks.lean`.

Keep the manifest, spec, answer sources and parent proof. Recompose after moving the project. A missing dependency, cycle, mismatched proposition or forbidden assumption must fail. Local task receipts are feedback. The final [trust check](Trust.md) checks that the parent uses the answers and assembled results under the approved digest.
