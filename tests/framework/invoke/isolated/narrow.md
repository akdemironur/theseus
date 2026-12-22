# Install only the required siblings

This is a separate development check following [the isolated caller test](README.md).
It keeps both open objects, views and generated operation workers unchanged.
The provider sees a smaller set of declarations when elaborating the original
`cpp_install`. No new rule, operation, caller, or provider proof is supplied.

With that test's existing results in `prepared`, run from the project root.
The optional third argument has the same meaning as in [check.sh](check.sh).
Use the same installed Lean library and pinned Lean 4.37.1 tools.

```bash
s=tests/framework/invoke/isolated
out=$(mktemp -d)
bash "$s/narrow.sh" "$out/narrow" "$prepared"
```

The script checks a digest of the ordered project source paths and hashes
under each original installation audit. Its small import scanner is specific
to these pinned sources. For each family it builds a separate object root
from the corresponding public caller, ordinary worker, view and four check
objects under `$prepared/{Queue,Unique}/provider`, and the matching installed
project dependencies. Only the resulting root, the standard library and
external packages are on the positive search path. There is no fallback to
the full project library. Prepared objects, toolchain and packages remain
trusted inputs from the earlier check. Source digests cannot authenticate
object provenance on their own.

* For Queue the selected source ranges retain the operations on which the
  provider depends. They remove the old push selection, guard proofs for
  success and refusal, the push theorem and the completed API assemblies.
* For Unique the cut removes `Owner.giveUp`. Its four downstream modules
  recompile before linking. The original low-level `Owner.release` remains
  necessary for move and assignment. The audit requires that dependency in
  both siblings and forbids it in the generated release proof.

The two original installation audits are extended with [Narrow](Narrow.lean).
Each still checks eight endpoints and the separately compiled caller, with
five printed axiom reports. The added checks require absence of the named
predecessors from the environment, the real generated body and all four or
eight sibling operations in the installed result. A separate negative
environment imports the original untrimmed provider without calling any of
its operations. The absence check must reject the visible `Bounded.push` or
`Owner.giveUp` for the corresponding reason. The links return 0 and 20.
Named replay acknowledged six and eight regenerated modules respectively.
Logs, the exact positive source partitions and the rejection live under
each output's `logs`, `src` and `negative` directories.

| Lean source tokens | Queue | Unique |
| --- | ---: | ---: |
| Affected providers and link before | 2,826 | 3,133 |
| Same files after selection | 1,939 | 2,910 |
| Original installation audit | 345 | 573 |
| Extended audit including Narrow | 913 | 1,141 |
| Original project source closure | 400,853 | 434,624 |
| New positive project source closure | 400,534 | 434,969 |

With the comment-stripping lexer in [framework_measure.py](../../../../scripts/framework_measure.py),
the new positive closure union is 301 files and 507,010 tokens. Four native
translations account for 29,228 of those. The 546-token Narrow module counts
once in that union. Separate controls each emit 24 Lean tokens. The Bash
script adds 128 physical lines. The earlier proofs still exist and the
partitioning script also requires their sources. The counts describe what is
loaded or re-elaborated, not a reduction in the author's total work.

The method protects these installation environments from specified prior
solutions. It does not remove all generated helpers or all domain laws. The
ordinary worker's alternative caller remains visible. The existing proof
dependency check forbids that caller in the linked solution. These focused
checks do not alter the original job, prove first-attempt or automatic
qualification, or provide comparative timing.
