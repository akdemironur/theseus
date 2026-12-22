"""Invented slot and counter records only. No project, driver, Lake or Lean imports."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_edit as e
import b1_edit_lake as adapter


def fixture():
    slots, routes = {}, {}
    for row, arms in [("edit", ["clean", "warm-lake", "warm-reuse"]),
                      ("reuse", ["declaration-only", "subproof"])]:
        for case in ["edit-a", "edit-b"]:
            for trial in range(1, 6):
                for i, arm in enumerate(arms if trial % 2 else arms[::-1]):
                    for output in ("fresh", "repeat"):
                        base = dict(row=row, case=case, trial=trial, order=i, arm=arm, output=output,
                                    history=None, edit=None, size=None, protocol="paired")
                        name = "slot/" + e.key(base)
                        slots[name] = dict(base, slot=name[5:], condition=None, lane="serial")
                        n = len(slots)
                        routes[name] = dict(command=e.key(n), output="arm-" + str(n), wave=n,
                                            ordinal=0, kind="driver")
    return slots, routes


def cost(elab, search=0, replay=0):
    return dict(setup=0, dependency=1, raw=elab+search+3, checking=3, validation=4, replay=replay,
                search=search, elaboration=elab)


def observation(r):
    mode, n, wave = r["mode"], r["trial"]-1, r["wave"]
    savings = mode == "subproof"
    policy = ["one", "two", "three"] * 2 if r["case"] == "edit-a" else ["a", "b"]
    values = [100, 119, 22, 70, 200] if savings else [101, 120, 130, 140, 150]
    parent = cost(values[n] if mode != "declaration" else 21, 0 if savings else 900,
                  3 if savings else 0)
    getter = cost(20, replay=0 if mode == "direct" else 1)
    site = "Observers.site" + ("A" if r["case"] == "edit-a" else "B")
    extra = [dict(schema="theseus.module-command/1", start=i*30, stop=i*30+3,
                  raw=3, checking=0, elaboration=3, name=None, kind="Lean.Parser.Command.open",
                  kernelLabels=[], intervals=[]) for i in range(14 + int(r["case"] == "edit-b"))]
    row = extra[-4]
    start = row["start"]
    row.update(stop=start+12, raw=12, checking=6, elaboration=6, name=site,
               kind="Lean.Parser.Command.declaration",
               kernelLabels=[f"typechecking declarations [{site}{s}]" for s in ("._proof_1","._proof_2","")],
               intervals=[dict(start=start+i, stop=start+j) for i,j in [(1,2),(3,5),(6,9)]])
    totals = {f: parent[f]+getter[f]+sum(x.get(f, 0) for x in extra) for f in parent}
    return dict(role=e.key(r), status=e.key(["status", wave]), environment=e.key("test"),
                usage=dict(startNs=wave*100, endNs=wave*100+90, outcome="passed"),
                before=e.key(r["owner"]), after=e.key(wave),
                source=e.key([r["case"], mode]), policy=policy, view=dict(totals=totals,
                    attempts=[] if savings else policy.copy(), parent=dict(costs=parent, intervals=[]),
                    getter=dict(costs=getter, intervals=[]), extra=extra, span=totals["raw"]+4, gaps=4))


class Counters(unittest.TestCase):
    def setUp(self):
        self.slots, self.routes = fixture()
        self.ordered = e.roles(self.slots, self.routes)
        self.observations = list(map(observation, self.ordered))

    def result(self):
        return e.reduce_series(self.ordered, self.observations)

    def test_roster(self):
        self.assertEqual(len(self.ordered), 100)
        self.assertEqual(len({r["owner"] for r in self.ordered}), 40)
        self.assertEqual([r["arm"] for r in self.ordered[:12:2]],
                         ["clean", "warm-lake", "warm-reuse", "warm-reuse", "warm-lake", "clean"])
        self.assertEqual([r["arm"] for r in self.ordered[60:68:2]],
                         ["declaration-only", "subproof", "subproof", "declaration-only"])
        for r in self.ordered:
            self.assertEqual(r["ownerDirectory"], self.routes[r["owner"]]["output"])
            self.assertLessEqual(self.routes[r["owner"]]["wave"], r["wave"])

    def test_median_of_differences(self):
        report = self.result()
        self.assertEqual(len(report["comparisons"]), 12)
        self.assertIs(report["editMediansPositive"], True)
        self.assertIsNone(report["outcome3"])
        self.assertFalse(report["acceptance"])
        group = report["comparisons"][0]
        self.assertEqual(group["median"]["totals.elaboration"], 1)
        self.assertEqual(group["median"]["steps"], 6)
        self.assertEqual(group["median"]["totals.search"], 900)
        self.assertEqual([p["difference"]["parent.elaboration"] for p in group["pairs"]], [1, 1, 108, 70, -50])

    def test_module_partition(self):
        original = deepcopy(self.observations)
        report = self.result()
        self.assertEqual(original, self.observations)
        self.assertEqual(report["schema"], "theseus.b1-edit-counters/2")
        for source, output in zip(original, report["observations"], strict=True):
            old = source["view"]
            a = output["role"]["case"] == "edit-a"
            site = "Observers.siteA" if a else "Observers.siteB"
            n = 13 if a else 14
            self.assertEqual(output["moduleSetup"], dict(commands=n, raw=3*n))
            self.assertEqual(output["site"], dict(raw=12, checking=6, elaboration=6))
            self.assertEqual(output["siteChecks"], {site+"._proof_1":1,site+"._proof_2":2,site:3})
            self.assertEqual(output["extra"],old["extra"])
            self.assertEqual(output["totals"],dict(old["totals"],setup=3*n))
            self.assertEqual(output["totals"]["raw"], sum(output[k]["raw"] for k in
                             ("moduleSetup","site","parent","getter")))

    def test_site_and_setup_deltas(self):
        a = self.result()["observations"][0]
        b = deepcopy(a)
        b["moduleSetup"]["raw"] += 5
        b["site"]["checking"] += 2
        b["siteChecks"]["Observers.siteA"] += 2
        difference = e.delta(a,b)
        self.assertEqual(difference["moduleSetup.raw"], -5)
        self.assertEqual(difference["site.checking"], -2)
        self.assertEqual(difference["siteChecks.Observers.siteA"], -2)

    def test_setup_mutations(self):
        rows = self.observations[0]["view"]["extra"]
        for index, mutation in [
            (-4,dict(name="Observers.siteB")), (-4,dict(kernelLabels=[])), (-4,dict(intervals=[])),
            (-4,dict(checking=5,elaboration=7)), (-4,dict(name=None)),
            (2,dict(checking=1,elaboration=2)), (2,dict(start=30,stop=33)),
            (2,dict(name="Observers.siteA",kind="Lean.Parser.Command.declaration")),
            (2,dict(kind="Lean.Parser.Command.declaration"))]:
            with self.subTest(change=mutation), self.assertRaises(ValueError):
                changed = deepcopy(rows)
                changed[index].update(mutation)
                e.module_costs("edit-a",changed)

    def test_no_speed_threshold_for_subproof(self):
        groups = self.result()["comparisons"][8:]
        for g in groups:
            self.assertEqual(g["row"], "reuse")
            self.assertNotIn("strictlyPositive", g)
            self.assertLess(g["median"]["parent.elaboration"], 0)
            self.assertGreater(len(g["omittedFromParentTrace"]), 0)

    def test_zero_on_one_edit_one_pass(self):
        for r, o in zip(self.ordered, self.observations, strict=True):
            if (r["case"], r["arm"], r["output"]) == ("edit-b", "warm-lake", "repeat"):
                v = o["view"]
                for row in [v["parent"]["costs"], v["totals"]]:
                    row["raw"] -= 1
                    row["elaboration"] -= 1
                v["span"] -= 1
        report = self.result()
        self.assertFalse(report["editMediansPositive"])
        self.assertEqual(sum(g.get("strictlyPositive") is False for g in report["comparisons"]), 1)

    def test_missing(self):
        self.observations.pop()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            self.result()
        self.slots.popitem()
        with self.assertRaisesRegex(ValueError, "missing edit slot"):
            e.roles(self.slots, self.routes)

    def test_aliases(self):
        left, right = self.ordered[0]["key"], self.ordered[1]["key"]
        for f in ("command", "wave", "output"):
            routes = deepcopy(self.routes)
            routes[right][f] = routes[left][f]
            with self.subTest(alias=f), self.assertRaises(ValueError):
                e.roles(self.slots, routes)

    def test_crossed_pair(self):
        self.observations[1], self.observations[2] = self.observations[2], self.observations[1]
        with self.assertRaisesRegex(ValueError, "crossed"):
            self.result()

    def test_duplicate_lake_receipt(self):
        self.observations[60]["status"] = self.observations[0]["status"]
        with self.assertRaisesRegex(ValueError, "duplicate process"):
            self.result()

    def test_censored(self):
        for field, val in [("outcome", "timeout"), ("startNs", 5), ("endNs", 10**15)]:
            row = self.observations[40]["usage"]
            old = row[field]
            row[field] = val
            with self.subTest(name=field), self.assertRaisesRegex(ValueError, "failure or overlap"):
                self.result()
            row[field] = old

    def test_missing_validation(self):
        self.observations[4]["view"]["parent"]["costs"]["validation"] = 0
        with self.assertRaisesRegex(ValueError, "search or validation"):
            self.result()

    def test_repeated_search(self):
        self.observations[62]["view"]["attempts"] = ["one"]
        with self.assertRaisesRegex(ValueError, "attempt coverage"):
            self.result()

    def test_two_command_only(self):
        self.observations[5]["view"]["extra"] = []
        with self.assertRaisesRegex(ValueError, "command coverage"):
            self.result()

    def test_duplicate_charge(self):
        self.observations[0]["view"]["totals"]["validation"] += 3
        with self.assertRaisesRegex(ValueError, "whole module total"):
            self.result()

    def test_warm_clone(self):
        self.observations[4]["before"] = "different"
        with self.assertRaisesRegex(ValueError, "warm starting inventories"):
            self.result()

    def test_source(self):
        self.observations[2]["source"] = "replaced"
        with self.assertRaisesRegex(ValueError, "source mismatch"):
            self.result()

    def test_assignment(self):
        self.observations[62]["view"]["getter"]["costs"]["replay"] = 0
        with self.assertRaisesRegex(ValueError, "node replay"):
            self.result()


class Diagnostics(unittest.TestCase):
    def setUp(self):
        entries = [dict(level="trace", message="compile"), *[
            dict(level="info", message="X.lean:" + position + ": " + payload)
            for position, payload in zip(["2:0", "2:5", "3:9", "3:0"], ["a","b","c","d"], strict=True)]]
        self.trace = dict(schemaVersion="2025-09-10", synthetic=False, log=entries)
        self.log = ("job\nℹ [6/6] Built X (2s)\n" +
                    "".join(r["level"] + ": " + r["message"] + "\n" for r in entries) +
                    "Build completed successfully (6 jobs).\n")
        self.src = b"import Base\ncost_theorem x\ncost_cmd #print axioms x\n"
        self.layout = [("proof", self.src.index(b"cost_theorem"), self.src.index(b"cost_cmd")-1),
                       ("Lean.Parser.Command.printAxioms", self.src.index(b"#print"), len(self.src)-1)]

    def read(self):
        return adapter.messages(self.log, self.trace, "X", "compile", self.src, self.layout, True)

    def test_copy(self):
        old, new = {"a": "before"}, {"a": "after"}
        adapter.inventory(dict(arm="clean"), {}, new, new, {})
        adapter.inventory(dict(arm="warm-lake"), old, new, new, old)
        with self.assertRaisesRegex(ValueError, "prior answer"):
            adapter.inventory(dict(arm="clean"), old, new, new, old)
        with self.assertRaisesRegex(ValueError, "prior or unchanged"):
            adapter.inventory(dict(arm="warm-reuse"), new, new, new, new)
        with self.assertRaisesRegex(ValueError, "edited artifact"):
            adapter.inventory(dict(arm="warm-reuse"), old, old, new, old)

    def test_own_build(self):
        self.assertEqual(self.read(), "a\nb\nc\nd")

    def test_replayed(self):
        self.log = self.log.replace("Built", "Replayed")
        with self.assertRaises(ValueError):
            self.read()

    def test_wrong_site(self):
        self.trace["log"][2]["message"] = "X.lean:1:0: b"
        self.log = self.log.replace("X.lean:2:5:", "X.lean:1:0:")
        with self.assertRaisesRegex(ValueError, "outside command"):
            self.read()

    def test_wrong_command(self):
        self.trace["log"][0]["message"] = "other"
        with self.assertRaisesRegex(ValueError, "module trace"):
            self.read()

    def test_extra_diagnostic(self):
        self.log += "other\n"
        with self.assertRaisesRegex(ValueError, "log mismatch"):
            self.read()


if __name__ == "__main__":
    unittest.main()
