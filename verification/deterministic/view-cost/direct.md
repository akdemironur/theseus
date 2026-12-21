# Passing individual operations to the two public clients

The concrete bundle remains cheaper for both pairs. Passing individual
rules adds **194 authored tokens for Queue and 283 for Unique** compared
with the concrete bundle. The generated description adds another 1,214
and 984 respectively over these handwritten links. The new links supply
the missing two-client comparison for the [method-only rows](README.md).

## What the proof changes

[DirectQueue](../../../tests/framework/views/DirectQueue.lean) takes the
entry equation and five rules for one program and view.
[DirectUnique](../../../tests/framework/views/DirectUnique.lean) takes
the equation and nine rules, including separate assignment and self-move.
Each open adapter builds `Spec` exactly once as the last argument to the
existing public caller. The clients still demand the full contract even
when their code needs fewer operations.

[Queue links](../../../tests/framework/views/DirectQueueLink.lean) and
[Unique links](../../../tests/framework/views/DirectUniqueLink.lean)
supply each operation separately at the real program. They use the
original header equalities and the concrete view. Queue destruction takes
the program directly. Queue returns 0 and 20, Unique returns 42 and 20.
All four results are `VerifiedMain` with an impossible exception post.
The C++, translations, contracts, method proofs and consumer proofs are
unchanged.

[Controls](../../../tests/framework/views/DirectControls.lean) leave one
explicit premise open at each result. All four incomplete applications
fail. Queue A rejects push for pop and Unique A rejects self for distinct
assignment. Both B proofs reject destruction at A. Filling just the typed
hole with the correct method recovers each result.

[DirectAudit](../../../tests/framework/views/DirectAudit.lean) compares
types by kernel conversion against each repair, both prior concrete and
generated routes and the wrapped Queue route. It inspects the actual
lambda arguments, record constructor, rule applications and program
bindings. It follows theorem bodies and types for each role and all five
proof module payloads. It rejects the previous implementation theorems,
Queue's certified bundle, previous linked endpoints and generated
installations in those dependencies. The concrete link modules import
`Implementation` for individual methods defined there. This check concerns
proof dependencies. The old provider declarations remain in the imported
environment. Only `propext`, `Classical.choice` and `Quot.sound` are admitted.

## Focused check

From the project root use the project's installed Lean dependencies and
the ordinary Library modules including both `Link` modules. Set `FIXTURES`
to the Lean search roots containing `tests.framework.AuditModules` with
`tests.framework.KernelDeps` and the flat `Queue`, `QueueDescription` and
`Unique` modules from [the view examples](../../../tests/framework/views/).
The first five modules need only the project libraries and their own
earlier modules. The final audit reads the comparison fixtures.

```sh
set -eu
out=$(mktemp -d)
src=tests/framework/views
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH):${FIXTURES:?set the fixture roots}"
set -- DirectQueue DirectUnique DirectQueueLink DirectUniqueLink DirectControls DirectAudit
for name do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$name.olean" "$src/$name.lean"
done
leanchecker -v "$@"
```

The six modules passed focused elaboration and named replay. The audit
runs during elaboration. The replay checks the new declarations with
installed imports and does not repeat the elaborator checks.

## Comparable spans

Use [the same lexical policy](README.md) for the reviewed source union
through both clients. M counts proofs, adapters and hints. U adds public
statements, domain laws, models, representations and invariants. H also
includes setup. All figures are tokens except the final column.

| Route | M | U | H | H lines |
| --- | ---: | ---: | ---: | ---: |
| Queue individual rules | 9,033 | 12,281 | 13,267 | 1,049 |
| Queue concrete bundle | 8,989 | 12,087 | 13,040 | 1,027 |
| Queue wrapped bundle | 8,977 | 12,124 | 13,157 | 1,040 |
| Queue generated | 8,963 | 13,495 | 14,503 | 1,147 |
| Unique individual rules | 9,946 | 14,938 | 16,373 | 1,325 |
| Unique concrete bundle | 9,861 | 14,655 | 16,063 | 1,301 |
| Unique generated | 9,954 | 15,922 | 17,396 | 1,417 |

Start from `b` in [sites.json](sites.json). Remove only the selected
`Link` spans and the `install` proof in `Implementation` at lines 33–35
for Queue or 38–41 for Unique. Keep the `Spec` declaration, `Links`,
the entry checks and all method work. The provider including the public
record now costs 9,457 H and 11,419 H. The method order and recovery
prices from the earlier comparison carry over.

| Replacement at the boundary | Setup | Statements | Adapters | H |
| --- | ---: | ---: | ---: | ---: |
| Queue removed | 46 | 38 | 54 | 138 |
| Queue added | 79 | 188 | 98 | 365 |
| Unique removed | 44 | 38 | 61 | 143 |
| Unique added | 71 | 236 | 146 | 453 |

For reproducibility these are the complete additional line assignments.
Each number is an inclusive line end, starting at 1 and continuing after
the preceding range. S means shared setup, C public statement, T adapter
and Z separate audit. Within each file the first C/T pair belongs to A,
the second to B. This snippet prints tokens per range with the project
lexer.

```sh
python3 -IB - <<'PY'
from pathlib import Path
import runpy
meter = runpy.run_path("scripts/framework_measure.py")
for name, ends in {
    "Queue": "9S 13C 15T 19C 21T 23Z 25S",
    "QueueLink": "7S 8C 11T 12C 15T 17Z 19S",
    "Unique": "8S 13C 15T 20C 22T 24Z 26S",
    "UniqueLink": "7S 8C 12T 13C 17T 19Z 21S",
}.items():
    text = Path(f"tests/framework/views/Direct{name}.lean").read_text()
    lines = meter["strip_comments"](text, ".lean").split("\n")
    start = 0
    for item in ends.split():
        end = int(item[:-1])
        print(name, item, sum(len(meter["WORD"].findall(s)) for s in lines[start:end]))
        start = end
    assert start == len(text.splitlines())
PY
```

Each second use adds only new path and line pairs. Both orders give the
same two-client union.

| H tokens | A first | Add B | B first | Add A | Shared |
| --- | ---: | ---: | ---: | ---: | ---: |
| Queue individual | 12,860 | 407 | 12,758 | 509 | 12,351 |
| Unique individual | 12,907 | 3,466 | 15,060 | 1,313 | 11,594 |

The four `#print axioms` lines per family add 16 tokens each family.
Controls cost 428 and the audit 1,061 separately across both families.
At whole-file granularity replace the old `Link` file by both new proof
files per family, including their prints. Within the earlier import
boundary this gives 47,775 for Queue and 64,950 for Unique. That scope
still charges unused code in imported modules. Costs depend on these
explicitly repeated signatures. They give no timing comparison, global
infrastructure deduction, complete effort ledger or acceptance credit.
