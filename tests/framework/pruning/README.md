# Rechecking removable proof hints

From the repository root, with the normal Theseus dependencies already
built and GNU time available, run the following commands.

```sh
work=$(mktemp -d)
python3 -B tests/framework/pruning/test_prune.py
python3 -B tests/framework/pruning/prune.py "$work/run"
python3 -B tests/framework/pruning/account.py "$work/run" "$work/report.json"
```

These commands leave the checkout unchanged. Keep the new directory.
`accepted.json` is written only after every required check passes.
Each trial has its own search path, source modules, ordered budget,
commands, output, profiles and reversible `remove.diff` and `restore.diff`.
Use the diffs in that trial's directory. Its files have private module names.

## Scope and decision

This is an interactive development experiment with a preselected finite
set of candidate entries. The eight entries and their expected controls are
in `prune.py`. The implementation was developed against these public proofs.
A successful trial changes only the listed byte range. The replay first
checks the native C++ import for both headers and all six executables,
then reconstructs both original packages. Each singleton starts from its
own original. The last pass builds both packages again with all accepted
deletions present. A disagreement with the expected trial outcome,
an unknown failure, a resource limit or a changed input stops acceptance.

The closed packages remap the internal imports of copies of existing
modules. All other imports, declaration names and theorem bodies are
preserved before the deletions. No production module or public registration
is rewritten. The workspaces deliberately have no consumers outside the
two lists in `prune.py`. Each successful trial checks the entire selected
package, including unmodified siblings. It pins project dependencies
including imported registration modules, binds generated files to source
by exact reconstruction, records the declaration surface and import order,
runs dependency and axiom audits and independently replays the selected
objects with `leanchecker`. The recorded type hashes are a drift diagnostic.
The byte comparison, ordinary elaboration and kernel replay check the
actual statements. These trials give no permission to change registrations
in a global environment or to skip other consumers in a deployment.

- The scan includes the original object-cursor `WhileSearch.scan` with all
  16 conditions and the distinct generic traversal used by the raw and
  cursor dispatchers. Both implementations, the pointer, cursor and
  guarded callers, both link routes, adequacy, independent witnesses and
  original negative examples are rebuilt. The direct scan has no imported
  traversal proof as a dependency. The audits check the separate roles.
- UniqueInt includes the open move and release-then-adopt commands, ledger
  provider, all ten registered operations in exact lookup order, launch
  callers A and B, the three cleanup-aware callers, links, adequacy,
  disposal histories and negative checks for wrong results, missing and
  ambiguous interfaces. A separate malicious registration is imported
  through an intermediate module and must fail specifically at the
  registration-order audit. Every accepted package also rechecks a changed
  observable control. The scan rejects zero rank and unpaid cost.

A failed operation cannot issue an object to a dependent proof. Its
`rejected.json` names the blocked suffix. The accounting includes its
attempted inputs, elapsed work and any successful earlier modules. It
never values a failed proof as a free solution.

## Findings on the pinned inputs

| Removed entry | Why removal succeeds |
| --- | --- |
| `suffix-shape` | The suffix projection already reduces to the type required by `more`. |
| `frame-shape` | Case analysis already exposes the constructor of the shift relation. |
| `stack` | The traversal continuation supplies the stack argument of `While.account`. |
| `other-items` | After specifying the focused owner, the remaining ledger follows from the permutation. |

| Retained entry | Failure under the original script |
| --- | --- |
| `init-shape` | Rewriting cannot find the size projection while the validity definition stays folded. |
| `step-size` | Arithmetic lacks the cursor-frame size equality needed for the exact miss charge. |
| `exit-mode` | The stop lemma's mode is unresolved when checking the room argument. |
| `cast` | The move call cannot infer the source variable's expression metadata. |

“Required” here applies to these scripts with the other inputs fixed.
Different proofs might remove more. Single-entry trials establish no
minimality claim.

## Accounting

The report uses the launch lexer and complete physical lines. A line has
one primary category. The original line spans remain visible even after
a deletion. Mixed proof and hint lines are counted as hints. Scope and
import scaffolding are adapters. M is proof, adapter and hint. U includes
the complete authored scope, including selected controls. The report
gives each role, each dependent module's deduplicated union and the whole
package. Generated copies are itemized separately. The sensitivity total
also includes retained project sources, C++, generated imports and the
new study infrastructure once per path. External libraries and toolchain
sources are outside that total.

Every stage has a 45-second wall limit, one attempt and a single Lean
worker with the original proof options and logical bounds. The raw logs
contain VC choices, wall, CPU, peak RSS, object bytes and cumulative
profiling data. Trace windows are raw heartbeat spans of retained events
on each profiler thread, with synthetic wall-clock endpoints excluded.
Failures may have no trace. Search, proof construction and kernel work
can overlap in the profiles. The reported single ordered series supplies
budgets and proof checks only. No timing speedup is inferred.

The development run gave these physical line and lexical token counts for
the two complete selected packages. M and U both include selected controls.

| Package | M before → retained | U before → retained | Expanded value nodes |
| --- | --- | --- | --- |
| Scan | 586 / 6,086 → 584 / 6,054 | 763 / 9,874 → 761 / 9,842 | 1,390,609 → 1,390,307 |
| UniqueInt | 307 / 2,197 → 307 / 2,191 | 364 / 3,358 → 364 / 3,352 | 611,542 → 611,542 |

Compiled artifacts grew by 11,072 bytes for the scan and 8 bytes for
UniqueInt. The 10,494 lexical tokens of new study infrastructure outweigh
the 38 removed tokens. These
counts describe a simplification experiment on private copies. They earn
no reduction on the original launch panel.
