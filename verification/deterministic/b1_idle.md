# Replacing the destructor body

[OwnerCell](../../examples/deterministic/b/owner.hpp) keeps the same
destructor key and `noexcept` signature. The edit empties the body.
The null call of `reset` still clears the receiver and emits the same
single destructor entry. Its old payload stays live. For every supported
receiver with a live target, the measured path violates the `freed` field
of [Unique.Post](../../Theseus/Library/Unique/Public.lean) for **any**
choice of cost and writable region.

## What the current proof establishes

The [shared return proof](../../tests/framework/maintenance/IdleBody.lean)
executes the empty block, method exit and caller return. The
[one-field case](../../tests/framework/maintenance/IdleNarrow.lean)
reclaims just the automatic object and its member. The
[two-field case](../../tests/framework/maintenance/IdleWide.lean)
keeps the tag layout and tears members down in reverse order. Both use
the already proved prefix ending at the pending destructor. The complete
path terminates at the supplied ordinary continuation with its stack
suffix intact. The old output memory differs in both representations.

[Concrete witnesses](../../tests/framework/maintenance/IdleChallenge.lean)
start with an allocated integer 23 at block 1 and a live receiver at
block 2. They execute the imported method with null replacement and
prove the old postcondition false. The wide receiver has tag 31.
`Idle.stale` also contradicts an attempted match to the original
destructor receipt by projecting the actual first function lookup.
The rejection applies at every saved argument. These are execution
and dependency proofs. They do not install a replacement null contract
or derive a general converse to the separation logic rule.

The non-null sibling still satisfies its indexed transfer statement.
The independent edit uses two slots there. Earlier chronological edits
introduce a saved local, so the non-null charge is three.

| Current input | Null slots | Replacement slots | Imported tokens | Parent | Audit |
|---|---:|---:|---:|---:|---:|
| Independent body change | 7 | 2 | 5122 | 934 | 440 |
| Chronological body change | 8 | 3 | 5388 | 1538 | 432 |
| Then include edit | 8 | 3 | 5218 | 1538 | 432 |
| Then valid substitution | 8 | 3 | 5507 | 1538 | 432 |
| Then broken substitution | 8 | 3 | 5218 | 1538 | 432 |

The four chronological cases use identical generated proofs against
four different translations. Getter outcomes have [separate
evidence](b1_changes.md). The [reader](b1_idle.py) checks the full input
history, emitted translation and generated source bytes and the ordered
reports. Each audit inspects whole modules and the dependencies of the
witness, universal path, rejection and surviving sibling separately.

## Checking a projection

Run `python3 -IB -W error verification/deterministic/test_b1_idle.py -v`
for five process-free tests. The following example renders the independent
case from the project root. Repeat in separate directories with the
four chronological keys in `idle.PINS`. Each version uses `Pair.invB`.

```python
import sys
from pathlib import Path
sys.path.insert(0, "verification/deterministic")
import b1_idle as idle, b1_versions as v

files = {name: Path(name).read_text() for name in v.HEADERS}
item = v.selected(files, "B", "independent", idle.EDIT)
unit, proofs = idle.material(files, item)
for name, text in (item["files"] | proofs).items():
    dest = Path(sys.argv[1]) / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("x") as out:
        out.write(text)
```

Use the [one-field](b1_reset.md) and [wide](b1_wide.md) prerequisites
plus `BindingRead` and `tests.framework.AuditModules`. Compile the flat
maintenance files listed in `idle.COMMON` in order. From the version
directory import the current header and compile the following modules
with the project support roots on `LEAN_PATH`.

```sh
"$theseus" import examples/deterministic/b/owner.hpp InvB.lean --name Pair.invB \
  --library --declarations --include examples/deterministic/b --write
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in InvB IdleParent IdleAudit
do
  lean -j1 -DElab.async=false -R . -o "$m.olean" "$m.lean" > "$m.log" || exit 1
done
leanchecker -v IdleParent IdleAudit
```

Pass `files`, `item`, native text, generated source mapping and the
`IdleParent` and `IdleAudit` logs keyed by module to `idle.observe`.
Command provenance and kernel status are separate checks.

The focused checks used five prepared current imports. Four shared
modules cost 4,197 comment-stripped tokens and ten generated modules
9,254. Lean 4.37.1 elaborated the fourteen modules in 31.06 s. Named
kernel checking took 27.62 s. All 58 assumption reports listed only
`propext`, `Classical.choice` and `Quot.sound`. These observations used
one thread and per-child limits of 235 s and 12,500,000 KiB. They
exclude preparing imports, support and failed attempts. The first
attempts needed a preserved target hypothesis, a qualified cell name
and a common module root for the audit imports. No cross-arm savings
or acceptance credit follow from these measurements.
