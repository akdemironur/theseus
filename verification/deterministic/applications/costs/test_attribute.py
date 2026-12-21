"""Independent interval partition and attribution controls."""
from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import attribute as a
from reviewed import reviewed

MECHANICAL = {"adapter", "proof", "hint"}
EXCLUDED = {"setup", "generated", "audit"}


def validate(graph, result):
    rows = result["files"]
    selected = {f for f, d in graph["sources"].items()
                if f.endswith(".lean") and not f.startswith("generated/")
                and (d["expandedClosure"] or d["sharedClosure"])}
    a.require(set(rows) == selected, "coverage")
    states, conflicts = Counter(), Counter()
    for name, parts in rows.items():
        item, first, size = graph["sources"][name], 1, 0
        marked = item["kind"] == "generatedLean"
        for lo, hi, cost, state, choices, _, _ in parts:
            a.require(first == lo <= hi and cost >= 0, "interval " + name)
            first, size = hi+1, size+cost
            if name in result["excludedInventory"]:
                a.require("inventory" not in choices, "stale claim")
            if "review" in choices:
                a.require(state == "assigned", "review priority")
                label = choices["review"]
            elif marked:
                a.require(state == "marked", "generated")
                label = None
            elif len(set(choices.values())) > 1:
                a.require(state == "disputed", "conflict")
                for policy, category in choices.items():
                    if category in MECHANICAL:
                        conflicts[policy] += cost
                label = None
            elif "views" in choices or "pair" in choices:
                a.require(state == "extension", "missing extension")
                label, = set(choices.values())
            else:
                a.require(state == ({"walk": "traversal", "inventory": "declaration"}[next(iter(choices))]
                                    if choices else "unknown"), "coarse policy")
                label = None
            states[state] += cost
            if label in MECHANICAL:
                states["M"] += cost
            if label and label not in EXCLUDED:
                states["U"] += cost
        a.require(first == item["lines"]+1 and size == item["tokens"], "file total")
    for group, short in (("authored", "U"), ("mechanical", "M")):
        a.require(result["assignedAndExtension"][group]["tokens"] == states.pop(short), "combined")
    a.require(dict(states) == {s: v["tokens"] for s, v in result["totals"].items()
                               if s != "externalTranslations"}, "state totals")
    a.require(conflicts == {s: v["mechanical"]["tokens"] for s, v in result["alternatives"].items()},
              "conflict policy")


def reconstruct(graph):
    """Recover each reported range from the primary ledgers and physical source."""
    key = a.verify_graph(graph)
    claims, rejected, flags, shared = reviewed(graph)
    _, _, meter = a.count.readers()
    expected, groups, prices, preferred = {}, defaultdict(set), {}, {}
    disagreements = set()
    for path, record in graph["sources"].items():
        if not path.endswith(".lean") or path.startswith("generated/"):
            continue
        if not (record["sharedClosure"] or record["expandedClosure"]):
            continue
        text = (a.ROOT / path).read_bytes().decode()
        lines = meter["strip_comments"](text, ".lean").split("\n")
        intervals = []
        for i in range(1, record["lines"] + 1):
            k = path, i
            prices[k] = n = len(meter["WORD"].findall(lines[i-1]))
            labels = claims.get(k, {})
            choices = set(labels.values())
            if "review" in labels:
                state = "assigned"
                preferred[k] = labels["review"]
                if len(choices) > 1:
                    disagreements.add(k)
            elif record["kind"] == "generatedLean":
                state = "marked"
            elif not labels:
                state = "unknown"
            elif len(choices) > 1:
                state = "disputed"
            else:
                state = ("extension" if "pair" in labels or "views" in labels else
                         "traversal" if "walk" in labels else "declaration")
                preferred[k], = choices
            groups[state].add(k)
            info = [state, labels, flags.get(k, {}), k in shared]
            if intervals and intervals[-1][3:] == info:
                intervals[-1][1] = i
                intervals[-1][2] += n
            else:
                intervals.append([i, i, n, *info])
        expected[path] = intervals

    def stats(rows):
        return dict(files=len({p for p, _ in rows}), lines=len(rows), tokens=sum(prices[k] for k in rows))

    def bill(rows, policy=None):
        sums = defaultdict(lambda: dict(lines=0, tokens=0))
        for k in rows:
            name = preferred[k] if policy is None else claims[k][policy]
            labels = {name, "total"}
            if name in MECHANICAL:
                labels.add("mechanical")
            if name not in EXCLUDED:
                labels.add("authored")
            if name != "generated":
                labels.add("handwritten")
            for label in labels:
                sums[label]["lines"] += 1
                sums[label]["tokens"] += prices[k]
        return dict(sums)

    extras = groups["extension"]
    complete = {k for k in extras if all(r[3] == "extension" for r in expected[k[0]])}
    outside = {k for k in extras if not any(flags[k].get(src) for src in ("pair", "views"))}
    combined = groups["assigned"] | extras
    by_task, active_tasks = {}, {}
    for task in graph["expanded"]["tasks"]:
        task_lines = {k for k in combined if task in graph["sources"][k[0]]["expandedClosure"]}
        by_task[task], active_tasks[task] = bill(task_lines), bill(task_lines - outside)
    upstream = {}
    for source in ["pair", "walk", "views"]:
        selected = {k for k, decision in flags.items() if decision.get(source)}
        mentioned = {k for k in flags if source in flags[k]}
        upstream[source] = dict(selected=stats(selected), outside=stats(mentioned-selected))
    totals = {n: stats(ks) for n, ks in groups.items()}
    totals["externalTranslations"] = graph["all"]["overlay"]
    return dict(schema="theseus.source-categories/2", closure=key, policy=a.POLICY, manifests=a.TRUST,
                columns=["first", "last", "tokens", "status", "claims", "upstream", "historicShared"],
                files=expected, excludedInventory=rejected, totals=totals,
                retainedDisagreements=stats(disagreements), assignedAndExtension=bill(combined),
                activeExtension=bill(extras-outside), outsideExtension=bill(outside),
                assignedAndActive=bill(combined-outside), completeFiles=bill(complete), upstream=upstream,
                byTask=by_task, activeByTask=active_tasks, historicShared=stats(shared),
                sharedByStatus={s: stats(shared & keys) for s, keys in groups.items()},
                categories={n: bill(groups[n]) for n in ("assigned", "extension", "declaration", "traversal")},
                alternatives={src: bill(groups["disputed"], src) for src in ["inventory", "views"]},
                fullAttribution=None, acceptance=False)


def check_report(want, got):
    a.require(got.keys() == want.keys(), "category fields")
    for field, value in want.items():
        a.require(a.count.canonical(got[field]) == a.count.canonical(value), "changed " + field)


class Categories(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph = a.read_graph(GRAPH)
        cls.want = reconstruct(cls.graph)
        raw = RESULT.read_bytes()
        cls.r = json.loads(raw)
        a.require(raw == a.count.canonical(cls.r), "noncanonical categories")

    def test_partition(self):
        validate(self.graph, self.r)
        check_report(self.want, self.r)
        self.assertEqual(sum(map(len, self.r["files"].values())), 6681)
        self.assertEqual(len(self.r["excludedInventory"]), 24)
        self.assertEqual(self.r["assignedAndExtension"]["mechanical"]["tokens"], 85954)
        self.assertEqual(self.r["assignedAndExtension"]["authored"]["tokens"], 120049)
        self.assertEqual(self.r["totals"]["unknown"]["tokens"], 988496)
        self.assertFalse(self.r["acceptance"])
        self.assertIsNone(self.r["fullAttribution"])

    def test_task_omissions_and_hidden_totals(self):
        for key in ("byTask", "activeByTask", "assignedAndActive", "completeFiles", "retainedDisagreements",
                    "historicShared", "sharedByStatus", "upstream", "outsideExtension", "alternatives"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "changed " + key):
                check_report(self.want, {**self.r, key: {}})
        task = deepcopy(self.r["byTask"])
        task["fifo"]["authored"]["tokens"] += 1
        with self.assertRaisesRegex(ValueError, "changed byTask"):
            check_report(self.want, {**self.r, "byTask": task})

    def test_interval_substitution(self):
        # Keep every token subtotal while exchanging two categories with the same price.
        bad = deepcopy(self.r)
        edited = next(row for rows in bad["files"].values() for row in rows
                      if row[4].get("review") == "proof" and row[2] > 0)
        edited[4]["review"] = "adapter"
        with self.assertRaisesRegex(ValueError, "changed files"):
            check_report(self.want, bad)
        for col in (5, 6):
            bad = deepcopy(self.r)
            edited = next(row for rows in bad["files"].values() for row in rows if row[col])
            if col == 5:
                edited[5] = {}
            else:
                edited[6] = 1
            with self.assertRaisesRegex(ValueError, "changed files"):
                check_report(self.want, bad)

    def test_closure_identity(self):
        bad = deepcopy(self.graph)
        bad["expanded"]["tasks"]["fifo"]["whole"]["python"]["tokens"] += 1
        with self.assertRaisesRegex(ValueError, "unreviewed closure"):
            a.report(bad)
        p = self.graph["hashOnly"][0]
        bad = deepcopy(self.graph)
        bad["sources"][p]["expandedClosure"] = ["tree"]
        with self.assertRaisesRegex(ValueError, "unreviewed closure"):
            a.verify_graph(bad)
        for target, why in [("price", "digest-only price"), ("hash", "input drift"),
                            ("subtotal", "digest-only subtotal"), ("full", "full source set")]:
            bad = deepcopy(self.graph)
            if target == "price":
                bad["sources"][p]["tokens"] += 1
                bad["hashPrice"]["tokens"] += 1
            if target == "hash":
                bad["sources"][p]["sha256"] = "e" * 64
            if target == "subtotal":
                bad["hashPrice"]["lines"] += 1
            if target == "full":
                bad["sourceSet"] = "d" * 64
            self.assertEqual(a.identity(bad), a.POLICY)
            with self.subTest(target=target), self.assertRaisesRegex(ValueError, why):
                a.verify_graph(bad)

    def test_scope_prices(self):
        r = self.r
        self.assertEqual(r["historicShared"], dict(files=98, lines=9647, tokens=127795))
        self.assertEqual(r["sharedByStatus"]["unknown"], r["historicShared"])
        self.assertEqual(r["outsideExtension"]["total"], dict(lines=462, tokens=5831))
        self.assertEqual(r["assignedAndActive"]["mechanical"]["tokens"], 80705)
        self.assertEqual(r["assignedAndActive"]["authored"]["tokens"], 114514)
        for label in ("total", "mechanical", "authored"):
            for unit in ("lines", "tokens"):
                self.assertEqual(r["assignedAndActive"][label][unit] + r["outsideExtension"][label][unit],
                                 r["assignedAndExtension"][label][unit])

    def test_changed_input(self):
        name, = [p for p in self.r["excludedInventory"] if p.endswith("/ClientExit.lean")]
        bad = deepcopy(self.r)
        bad["files"][name][0][4]["inventory"] = "proof"
        with self.assertRaisesRegex(ValueError, "stale claim"):
            validate(self.graph, bad)

    def test_conflict(self):
        bad = deepcopy(self.r)
        row = next(s for s in bad["files"]["Theseus/Library/Queue/Calls.lean"] if s[3] == "disputed")
        row[3] = "extension"
        with self.assertRaisesRegex(ValueError, "conflict"):
            validate(self.graph, bad)

    def test_double_credit(self):
        bad = deepcopy(self.r)
        bad["assignedAndExtension"]["mechanical"]["tokens"] += 2658
        with self.assertRaisesRegex(ValueError, "combined"):
            validate(self.graph, bad)

    def test_priority(self):
        self.assertEqual(a.status(False, {"review": "domain", "inventory": "proof"}), "assigned")
        self.assertEqual(a.status(False, {"views": "domain", "inventory": "proof"}), "disputed")
        self.assertEqual(a.status(True, {"inventory": "proof"}), "marked")
        with self.assertRaisesRegex(ValueError, "marker"):
            a.status(True, {"review": "proof"})


if __name__ == "__main__":
    GRAPH, RESULT = [Path(p).resolve(strict=True) for p in sys.argv[1:3]]
    del sys.argv[1:3]
    unittest.main(verbosity=2)
