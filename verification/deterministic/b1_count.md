# Signed count under source edits

[The parent generator](b1_count.py) checks the two signed overloads
of [hit_count](../../examples/deterministic/count.hpp) against the current
`Pair.invA`. The [getter checks](b1_changes.md) cover a separate method.
A successful getter check carries no evidence for either overload.

## A shared update law

The [schema](../../Theseus/Framework/AlgorithmCount.lean) accepts prefix
increment and assignment of the old signed counter plus one. The
[position reader](../../tests/framework/algorithms/CountSelection.lean)
records the two extra operand labels for an assignment. The program
must match the complete reconstructed definition, operator definitions,
layout, locals, individual expression sites and dispatch evidence.
`Ready.increment` in [the frame proof](../../Theseus/Framework/AlgorithmFrame.lean)
proves the same zero-allocation transition in both cases. The assignment
uses the current live slot for its load, checked addition and write. Its
signed headroom comes from the remaining length in the traversal.
The edit label selects the expected history observation only.

Both positive roots prove `Spec` on all admitted ranges with the
[original preconditions](count.md). The input contract covers the
element type, live storage, endpoints, signed length and allocation room.
Each client calls this rule at an arbitrary ordinary continuation. The
separate execution witness exercises empty, duplicate and absent data.
It checks an exact return, cursor frame and common endpoint including
retired slots. The pointer needs two. The object needs three, twelve
and six respectively, including the terminating comparison.

## Development observations

| Source version | Pointer | Position | Guard and operator receipt | Reports |
|---|---|---|---|---:|
| Rename the key | Spec | Spec | Retained | 13 |
| Move the template | Spec | Spec | Changed guard location | 13 |
| Replace increment with assignment | Spec | Spec | Retained | 13 |
| Replace inequality with equality | Spec | Counterexample | Changed operator | 10 |
| Chronological through flags | Spec | Counterexample | Changed operator and earlier edits | 9 |

In the independent operator change the object's whole caller body and
guard site still match. The invoked comparison keeps its signature.
The duplicate example starts on a valid live range with distinct current
and end pointers. The new comparison stops immediately, returning 0
with three retired slots. Counting gives 2 and the original bill is
twelve. `Broken.counterexample` proves an actual execution under the
admitted input. Both comparison failures have their own execution proofs.

An additional C++ control changed just the assignment literal from 1
to 2. Native import, readback and translation compilation succeeded.
Lean rejected both `raw.fn = d.fn` and the schema lookup with the
identical pointer proof used for the assignment above.

The dependency checks cover all current declarations and separately
follow each client and witness. The operational counterexample must
depend on both silent path rules and its input proof. Across five input
directories the 58 reports use only `propext`, `Classical.choice` and
`Quot.sound`. Named replay covered all 15 generated modules, the eight
affected support modules, `CountSelection` and `CountRuns`. The three new
native modules also received named checks. Two inputs use the already
prepared current translations.

Single-thread development timings for the final versions were 55.39 s
for ten applications, 13.25 s for five dependency audits and 77.71 s
for their named checks. The support replay took 34.63 s. These subtotals
exclude preparation and failed attempts. An earlier separate pointer
proof and an unsuccessful expanded object execution prompted the common
rule. That object attempt reached the 12,500,000 KiB address-space limit.
The [project lexer](../../scripts/framework_measure.py) counts an increase
of 255 tokens across the two shared Lean files and 113 in the selection
reader. The handwritten generator including its Lean templates costs
4,167, its tests 964. The five occurrences contain 74,930 translated
and 11,517 generated proof and audit tokens. These figures measure
implementation size. The earlier prototype is outside the delivered
source count.

The tests enumerate 22 histories and edit positions for A. Five have
the focused evidence above. The guard receipts use the initial public
import. Comparing with an authenticated immediate predecessor, linking
other include orders and pricing all four invalidation strategies require
separate evidence.

## Focused reproduction

Use the [count dependencies](count.md#reproduction) through `CountSelection`,
`CountRuns` and `CountPaths`, with the updated shared modules ahead of
other objects in the search path. Supply their ordered roots as
`LEAN_PATH`. Use a distinct external output directory for each input.
The example uses the independent assignment. For the other rows set
the history and edit from [the public order](b1_versions.py).

~~~sh
python3 -IB -W error verification/deterministic/test_b1_count.py -v
python3 -IB - <<'PY'
from pathlib import Path
import os, subprocess, sys, tempfile
sys.path.insert(0, "verification/deterministic")
import b1_versions as v, b1_changes as c, b1_count as b
files = {f: Path(f).read_text() for f in v.HEADERS}
item = v.selected(files, "A", "independent", "reachable-definition")
work = Path(tempfile.mkdtemp(prefix="signed-parent-"))
tools = dict(lean="lean", checker="leanchecker",
             importer=str(Path(".lake/build/bin/theseus").resolve()))
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=f"{work}:{os.environ['LEAN_PATH']}")
for name, text in {**item["files"], **b.sources(item)}.items():
    dest = work/name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(text)
for name, argv in list(c.recipe(item, work, tools))[:2]:
    assert name in ("write-InvA", "read-InvA")
    subprocess.run(argv, cwd=work, env=env, check=True)
c.native_text(item["translations"][0], (work/"InvA.lean").read_text(), item["files"])
mods = ["InvA", *b.roster(item)]
for m in mods:
    args = ["lean", "-j1", "-DElab.async=false", "-R", str(work),
            "-o", m+".olean", m+".lean"]
    text = subprocess.check_output(args, cwd=work, env=env, text=True)
    if m != "InvA":
        b.output(item, m, text)
receipt = subprocess.check_output(["leanchecker", "-v", *mods], cwd=work, env=env, text=True)
assert sorted(receipt.splitlines()) == sorted("replaying "+m for m in mods)
print(work)
PY
~~~
