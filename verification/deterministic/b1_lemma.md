# Isolated helper comparisons

The [adapter](b1_lemma.py) prepares nine ordered public `lemma` slots
from the pinned matrix. The comparison uses the same law at a given
site. Erase reaches the original caller returning 17. Reverse reaches
the IntList caller returning 42. Checksum ends at the invocation with
an arbitrary split loan, exact effect, restored representation and
answer. It makes no claim about a checksum main.

The method projection contains a single selected law, its application and,
where available, the matching main. The other arm declarations are excluded.
For erase, `LemmaCommon` supplies the authored countdown, writes, public
point-update rewrite and open caller using only the law type. Both chain
sites use the original `ChainCompareCaller`. Its imports contain earlier
proofs. Each audit checks the selected application, required proof path,
forbidden earlier proofs, assumptions and the complete projected module.
The two chain searches run independently before treating their helper
as reusable.

The public lookup fails on all three complete laws. Erase supplies an
explicit List rewrite after this refusal. Both chain uses require the
authored `asFold` induction and a List homomorphism proof. All those lines
are charged to the measured input. The explicit method supplies a direct
induction. The generated method retains the actual generalization,
constructor and rewrite trace, failures, unused successes and search cost.

The downstream `LemmaReject` retains the failed induction attempts, checks
a rewrite cycle via its exact pair of rules, and uses the selected law for
successful repairs. Erase retains the counterexample, compares against the
earlier point update and joins the selected main with a separate execution.
The chain tests inspect an intermediate link, wrong ordering, a stale end,
repeated child, and specialization to null. The scripts verify the chosen
method under each repaired proof. The earlier combined comparisons remain
available separately.

## Focused observations

| Site | Lookup tokens | Explicit tokens | Generated tokens | Generated search heartbeats |
| --- | ---: | ---: | ---: | ---: |
| Erase | 99 | 159 | 71 | 157,786 |
| Reverse | 274 | 166 | 52 | 1,244,927 |
| Checksum | 266 | 158 | 44 | 1,244,927 |

These columns cover only `NumericInput` using `framework_measure.WORD`
after comment removal. Across nine jobs the selected methods cost 1,289
tokens. The shared erase proof costs 543 per job where used. Rejection
tests and audits add 9,516 and 5,948 tokens respectively. The ledger records the
complete original files separately to avoid double counting.

The erase search chose candidate 1 after rejecting 0. Both chain searches
chose 3 after checking the same generalization, with 0, 1, 2 and 4 rejected
and 5 unused. All thirty newly projected modules and all nine named kernel
checks passed under Lean 4.37.1 with one thread. In seconds, the three
shared proof compilations took 4.97, the nine measured inputs 4.36, the
nine controls 6.27, the nine audits 32.19 and the nine checks 25.60 in
total per group. These are development observations using prepared imports.
They omit support preparation, translation, fresh replay and supervision.

## Integration

Run the process-free tests from the repository root.

```sh
python3 -IB -W error verification/deterministic/test_b1_lemma.py -v
```

To inspect the projected files in memory without dispatching a worker,
use the following command from the repository root.

```sh
python3 -IB - <<'PY'
from pathlib import Path
import sys
sys.path.insert(0,"verification/deterministic")
import b1_lemma as a
slots = a.base_slots(a.cov.policies()[1])
support = a.links.support()
for slot in slots.values():
    texts, case = a.design(Path.cwd(), slot, support)
    print(slot["case"], slot["arm"], [m for m in case["order"] if m in texts])
    print(texts["NumericInput"])
PY
```

For a new slot, compile the selected text in its own object directory.
The replay order for erase is `LemmaCommon NumericInput LemmaReject NumericCheck`.
For chains omit `LemmaCommon`. A named `leanchecker -v` receives only these
new modules for the focused exercise.

Use `b1_lemma.produce` and `b1_lemma.check` as the supervised controller and
independent reader. Require the exact nine source closures from `sources`
and eight adjacent serial edges from `project`. Any promotions remain
unbound. Individual supervisor inputs are `root, src, slot, job, pin`
followed by the supervisor callback for production or its authenticated
stamp for inspection. The supervisor must supply the reviewed job, clocks
and resource receipts. The reader reconstructs stages, marker output,
source costs, exact objects, import graph, kernel coverage and fresh
acknowledgements. Failure artifacts remain available for inspection.
A failure still needs independent complete charges. The supervised path
has not been exercised. A successful focused check gives no acceptance
or automatic-body credit.
