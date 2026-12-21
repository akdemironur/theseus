"""Synthetic controls on the static reader. No proof runner or private inputs."""
from copy import deepcopy
from pathlib import Path
import runpy
import unittest
import re

HERE = Path(__file__).resolve().parent
check = runpy.run_path(str(HERE / "check.py"))
timing = runpy.run_path(str(HERE / "times.py"))["timing"]
modules, sites, meter = check["load"]()
report = check["report"]


class Profile(unittest.TestCase):
    def test_tables(self):
        data = report(modules, sites, meter)
        guide = (HERE / "README.md").read_text()
        for path in re.findall(r"\]\(([^)]+)\)", guide):
            self.assertTrue((HERE / path).is_file(), path)
        tables = [[cell.strip() for cell in line.strip("|").split("|")]
                  for line in guide.splitlines() if line.startswith("| ")]
        core = list(data["core"].values())
        for cells, row in zip(tables[1:9], core, strict=True):
            arms = [row[a] for a in check["ARMS"]]
            self.assertEqual(cells[1:5], [str(x[k]["tokens"]) for x in arms for k in ("construction","use")])
            self.assertEqual(cells[5], " / ".join(str(x["imported"]["tokens"]) for x in arms))
        prices = [p[a] for p in data["byProjection"].values() for a in check["ARMS"]]
        for cells, row in zip(tables[10:18], prices, strict=True):
            cols = ["statement","construction","use","control","local","withSelectedImports"]
            self.assertEqual(cells[1:], [str(row[k]["tokens"]) for k in cols])
        changes = [r for delta in data["invalidations"].values() for r in delta.values()]
        for cells, row in zip(tables[19:], changes, strict=True):
            self.assertEqual(cells[2:], [str(row[a]["tokens"]) for a in check["ARMS"]])

    def test_scope(self):
        data = report(modules, sites, meter)
        self.assertEqual(len(data["core"]), 8)
        self.assertEqual(data["premiseGroupsPerArm"], 14)
        self.assertEqual(data["facts"]["uniquePlanPositions"], 11)
        self.assertEqual(data["facts"]["perRootPlanDemand"], 17)
        self.assertFalse(data["acceptance"])
        self.assertIsNone(data["checkerCostByRoot"])
        self.assertIsNone(data["dynamicObligations"])
        for module, source in modules.items():
            clean = meter["strip_comments"](source, ".lean")
            self.assertEqual(data["whole"][module]["tokens"], len(meter["WORD"].findall(clean)))
        for arm, expected in zip(check["ARMS"], [(1783,3673), (3090,3307)], strict=True):
            row = data["byProjection"]["union"][arm]
            self.assertEqual((row["local"]["tokens"], row["withSelectedImports"]["tokens"]), expected)
            for role in ("construction", "imported"):
                for unit in ("tokens", "lines"):
                    gross = sum(r[arm][role][unit] for r in data["core"].values())
                    self.assertEqual(gross, row[role][unit] + row["repeated"][role][unit])
            self.assertEqual(row["control"]["tokens"], 17)
        overlap = data["byProjection"]["union"]["shared"]["repeated"]["construction"]
        self.assertEqual(overlap, dict(lines=11, tokens=236))

    def test_edited_source(self):
        for key, old, new, message in [
            ("SharedLoops", "f.remaining", "init", "loop reads"),
            ("Direct", "f.charge.balance", "g.cost", "specialized effects"),
            ("Shared", "sourceB.refresh", "sourceA.refresh", "detached"),
            ("Shared", "Nested.body", "other", "reset proof"),
            ("ReuseReset", ".search cleanup", ".call cleanup", "read shape"),
            ("SharedIdentityAudit", "Copy.dispatch", "Copy.map", "identity edge"),
            ("Rejection", "body := Stmt.skip", "body := old", "different destructor"),
            ("SharedIdentity", "change 1 = 0", "change 0 = 0", "mutation"),
        ]:
            with self.subTest(key=key, old=old), self.assertRaisesRegex(ValueError, message):
                report({**modules, key:modules[key].replace(old, new)}, sites, meter)

    def test_edited_assignment(self):
        for mutate, message in [
            (lambda r: r["roots"].pop(), "different audit pairs"),
            (lambda r: r["roots"][0].__setitem__(3, "link live"), "supplied premise"),
            (lambda r: r["roots"][4][-1].__setitem__(5, "Shared:30-34"), "missing B read"),
            (lambda r: r["roots"][6][-1].__setitem__(5, "Shared:19-20"), "missing replay"),
            (lambda r: r["roots"][2][-1].__setitem__(6, "SharedLoops:80-81"), "mixed role"),
            (lambda r: r["invalidations"].pop(), "lost invalidation"),
            (lambda r: r["invalidations"].append(r["invalidations"][0]), "repeated invalidation"),
            (lambda r: r["invalidations"][0].__setitem__(3, "Shared:164-170"), "different mutation"),
        ]:
            bad = deepcopy(sites)
            mutate(bad)
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                report(modules, bad, meter)

    def test_receipt_scope(self):
        sample = """Command being timed: "lake env leanchecker -v A B"
Elapsed (wall clock) time (h:mm:ss or m:ss): 1:01.05
Exit status: 0
User time (seconds): 50.68
System time (seconds): 9.37
Maximum resident set size (kbytes): 500
"""
        scope = "leanchecker -v A B"
        self.assertEqual(timing(sample, scope), dict(cpuCs=6005, elapsedCs=6105, rssKiB=500))
        for bad in (sample.replace("A B", "A"), sample.replace("status: 0", "status: 1"),
                    sample + sample):
            with self.assertRaises(ValueError):
                timing(bad, scope)


if __name__ == "__main__":
    unittest.main()
