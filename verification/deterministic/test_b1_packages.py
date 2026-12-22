"""Synthetic records only. Mock each producer-dependent interface."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_packages as b

MATRIX = dict(rows=[dict(id="packages", applications=list(b.ORDER), controls=["link:bad"],
                         replay=["provider"], arms=["plain-lake", "source-package"],
                         protocol="compare", input="contract-only")],
              cases={name: dict(cohort="tutorial") for name in b.ORDER},
              protocols=dict(compare=dict(repeats=1, order="manifest", lane="serial"),
                             paired=dict(repeats=5, order="alternating", lane="serial",
                                         passes=["fresh", "repeat"])))
REVIEW = "a" * 64
LOCAL = b.local_sources


def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(b.coverage.encode(obj) + b"\n")
    return b.digest(path)


class Packages(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("no commands")))
        self.enterContext(patch.object(b.coverage, "policies", return_value=(None, MATRIX, None)))
        self.enterContext(patch.object(b.w, "environment", return_value={"LEAN_NUM_THREADS": "1"}))
        self.enterContext(patch.object(b, "local_sources"))
        self.enterContext(patch.object(b.c, "default_prefix", side_effect=lambda: self.root / "toolchain"))
        self.enterContext(patch.object(b.sdk, "check_sdk", return_value="b"*64))
        self.reader = self.enterContext(patch.object(b.sdk, "readers", return_value=(b.c, b.occurrences)))
        self.enterContext(patch.object(b.c, "expectations", side_effect=lambda t: self.bundles))
        self.enterContext(patch.object(b.c, "installed", side_effect=lambda *a: (self.plans, {}, {})))
        self.check_output = self.enterContext(patch.object(b.c, "check_output", side_effect=lambda *a: self.report))
        self.enterContext(patch.object(b.occurrences, "reference"))
        self.enterContext(patch.object(b.occurrences, "verify", side_effect=lambda obj, _: obj))

    def fixture(self, case="install-ba"):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        (self.root / "toolchain").mkdir()
        self.slot = next(s for s in b.coverage.slots(MATRIX, [])
                         if s["arm"] == "source-package" and s["case"] == case)
        self.src = dict(commit="c"*40, files={})
        self.job = b.bind(self.root, self.src, self.slot, True)
        self.folder = f = self.root / self.job["output"]
        target = b.ORDER[case][-1]
        count, size, n = b.w.SIZES[target]
        self.plans, self.bundles, claims, all_names = [], {}, {}, []
        for pkg in b.c.GROUPS[target]:
            mod, pin = b.RESULTS[pkg]
            path = "tests/framework/clients/" + mod + ".lean"
            self.src["files"][path] = dict(sha256=pin)
            self.bundles[pkg] = dict(files=[[path, pin]], pins=[])
            for d in [f / "bundles", f / "project/packages"]:
                write(d / pkg / "bundle.json", self.bundles[pkg])
            names = [t for k in b.NORMAL if b.ORDER[k][-1] == pkg for t, _, _ in b.NORMAL[k]]
            if pkg == "Both":
                names += ["InvokeCases.CombinedAB." + k for k in ("caller", "installed", "safe", "witness")]
            controls = [pkg + ".control" + str(j) for j in range((12 if pkg == "Both" else 6) - len(names))]
            self.plans.append(dict(b.c.recipe(pkg), roots=names, controls=controls))
            all_names.extend(names + controls)
            for i, name in enumerate(names + controls):
                claim = [mod, i, "result"]
                if name.startswith("InvokeCases."):
                    selector = name.endswith((".caller", ".witness"))
                    claim = ["tests.framework.invoke." + ("Combined" if selector else "InstallCombined"),
                             i, "selector" if selector else "link"]
                claims[name] = claim
        write(f / "build/verified.json", all_names)
        # Public recipe order with synthetic one-millisecond measurements.
        schedule = list(b.c.schedule(self.plans, False))
        self.jobs = [j for _, j, *_ in schedule]
        self.assertEqual(len(self.jobs), n)
        statuses = {j: dict(startMs=1000+i, endMs=1001+i, elapsedMs=1, exit=0)
                    for i, j in enumerate(self.jobs)}
        for j, status in statuses.items():
            write(f / "build/logs" / j / "status.json", status)
        modules = schedule[-1][3][1:]
        invocations = {j: dict(statuses[j], role=r) for r, j, *_ in schedule}
        roles = Counter(r for r, *_ in schedule)
        self.report = dict(invocations=invocations, replay=modules, totalChildMs=dict(roles),
                           coverage=dict(compiled=size, replayAcknowledgements=size, individuallyFresh=False,
                                         newBodyCredits=0, measuredClaims=count))
        obs = dict(schema="theseus.package.occurrence-audit/1", target=target, output=str(f / "build"),
                   modules=[dict(module=m) for m in modules], claims=claims,
                   moduleAcknowledgements=size, duplicateChecks=0, ordinaryCredits=0)
        write(f / "occurrences.json", obs)
        rows = []
        for i, (name, cwd, env, argv) in enumerate(b.steps(f, case), 1):
            out, err = b.streams(f, name)
            out.parent.mkdir(parents=True, exist_ok=True)
            err.touch()
            if name == "verify":
                out.write_text("".join(j + " 0 (1 ms)\n" for j in self.jobs)
                               + f"verified {target}, {count} claims\n")
                lo, hi = 900, 1300
            elif name == "occurrences":
                lo, hi = 1300, 1500
            else:
                action, pkg = name.split("-")
                verb = "created" if action == "create" else "installed"
                out.write_text(f"{verb} {pkg} v1 (1 sources)\n")
                lo, hi = 100*i, 100*(i+1)
            rows.append(dict(name=name, cwd=str(cwd), env=env, argv=argv,
                             startNs=lo*10**6, endNs=hi*10**6, exit=0))
        self.receipt = dict(schema=b.SCHEMA, review=REVIEW, command=b.key(self.job), sdk="b"*64,
                            target=target, startNs=1, endNs=1600*10**6, exit=0, steps=rows)
        self.reseal()

    def reseal(self):
        for row in self.receipt["steps"]:
            out, err = b.streams(self.folder, row["name"])
            row.update(stdout=b.digest(out), stderr=b.digest(err))
        self.receipt["artifacts"] = {n: b.w.snapshot(self.folder / n) for n in ("project", "build", "bundles")}
        self.before = {k: self.receipt[k] for k in ("command", "startNs", "endNs", "exit")}
        self.before["sha256"] = write(self.folder / "receipt.json", self.receipt)

    def check(self):
        return b.check_source(self.root, self.src, self.slot, self.job, REVIEW, self.before)

    def test_cases(self):
        for case, values in zip(b.ORDER, [[4, 4, 10, 10], [12, 18], [7], [7]], strict=True):
            self.fixture(case)
            result = self.check()
            self.assertEqual([r["normal"] for r in result["normal"].values()], values)
            self.assertEqual(result["installationOrder"], b.ORDER[case])
            # Each translated unit costs write, readback and compile. The four
            # audit tools, scope and complete named replay remain shared.
            expected = {p["name"]: 3 * len(p["translations"]) + sum(len(g["modules"])
                        for g in p["parts"]) for p in self.plans}
            self.assertEqual(result["ownerMs"], dict(expected, shared=6))
            self.assertEqual(sum(result["roleMs"].values()), result["childMs"])
            self.assertFalse(result["acceptance"] or result["ordinaryCredits"] or result["newBodyCredits"])
            self.assertIs(self.check_output.call_args.args[-1], False)
            with self.assertRaises(ValueError):
                b.bind(self.root, self.src, self.slot, True)

    def test_consumer_transition(self):
        self.fixture("install-ba")
        self.check()
        sdk = self.root / b.sdk.SOURCE
        self.reader.assert_called_once_with(sdk)
        steps = self.receipt["steps"]
        self.assertEqual([r["name"] for r in steps],
                         ["create-B", "create-A", "create-Both", "install-B", "install-A",
                          "install-Both", "verify", "occurrences"])
        for row in steps[:3]:
            self.assertEqual(row["cwd"], str(b.w.ROOT))
            self.assertNotIn("LEAN_PATH", row["env"])
        paths = [sdk/d for d in b.sdk.LIBS] + [self.root/"toolchain/lib/lean"]
        for row in steps[3:]:
            self.assertEqual(row["cwd"], str(sdk))
            self.assertEqual(row["argv"][:3], ["lean", "-j1", "--run"])
            self.assertEqual(row["env"]["LEAN_PATH"], ":".join(map(str, paths)))
            self.assertNotIn(str(b.w.ROOT), str(row))
        self.assertEqual(self.job["env"], steps[-2]["env"])
        self.assertEqual(self.job["argv"], steps[-2]["argv"])

    def test_resealed_producer(self):
        self.fixture()
        original = deepcopy(self.receipt)
        for edit in (lambda r: r.update(sdk="a"*64),
                     lambda r: r["steps"][3].update(cwd=str(b.w.ROOT)),
                     lambda r: r["steps"][-1]["env"].update(LEAN_PATH=str(b.w.ROOT)),
                     lambda r: r["steps"][-2]["argv"].__setitem__(0, "lake")):
            self.receipt = deepcopy(original)
            edit(self.receipt)
            self.reseal()
            with self.assertRaises(ValueError):
                self.check()

    def test_preserved_total_wrong_role(self):
        self.fixture("install-ab")
        stats = self.report["totalChildMs"]
        stats["write"] -= 1
        stats["provider"] += 1
        with self.assertRaisesRegex(ValueError, "role allocation"):
            self.check()

    def test_crossed_headers(self):
        self.fixture("install-ba")
        self.assertEqual(self.check()["includeOrders"],
                         {"Pair.clientAB": ["A", "B"], "Pair.clientBA": ["B", "A"]})
        for unit in self.plans[-1]["translations"]:
            if unit["decl"] in ("Pair.ba", "Pair.clientBA"):
                headers = unit["headers"]
                headers[1], headers[2] = headers[2], headers[1]
        with self.assertRaisesRegex(ValueError, "combined entry order BA"):
            self.check()

    def test_bind(self):
        self.fixture()
        outputs = set()
        for slot in b.coverage.slots(MATRIX, ["packages"]):
            if slot["arm"] == "plain-lake":
                with self.assertRaises(ValueError):
                    b.bind(self.root, self.src, slot)
                continue
            job = b.bind(self.root, self.src, slot)
            self.assertEqual(job["keys"], ["slot/" + slot["slot"]])
            self.assertEqual(job["argv"][-2], b.ORDER[slot["case"]][-1])
            outputs.add(job["output"])
        self.assertEqual(len(outputs), 44)
        self.slot["controls"] = []
        with self.assertRaises(ValueError):
            self.check()

    def test_reader_pins(self):
        modules = [b.SELF, b.sdk.SELF, b.w.SELF, b.w.AUDIT / "check.py", b.w.AUDIT / "occurrences.py",
                   b.w.AUDIT / "Occurrences.lean", *b.c.PINS, b.BASE / "packages/A.json"]
        synthetic = {"files": {str(m): {"sha256": "b"*64} for m in modules}}
        with patch.object(b, "__file__", str(b.w.ROOT / b.SELF)), \
             patch.object(b.sdk, "__file__", str(b.w.ROOT / b.sdk.SELF)), \
             patch.object(b, "digest", return_value="b"*64):
            LOCAL(synthetic, "A")
            synthetic["files"][str(b.w.AUDIT / "Occurrences.lean")]["sha256"] = "9"*64
            with self.assertRaisesRegex(ValueError, "package source"):
                LOCAL(synthetic, "A")

    def test_wrong_job(self):
        for field, value in [("keys", []), ("condition", "yes"), ("lane", "independent"),
                             ("env", {}), ("revision", "d"*40), ("policy", "9"*64),
                             ("output", "../wrong"), ("argv", ["select"])]:
            self.fixture("install-b")
            self.job[field] = value
            self.receipt["command"] = b.key(self.job)
            self.reseal()
            with self.assertRaises(ValueError):
                self.check()

    def test_resealed(self):
        self.fixture()
        original = deepcopy(self.receipt)
        for edit in [lambda rs: rs[0].update(exit=False), lambda rs: rs[-2].update(startNs=1050*10**6),
                     lambda rs: rs[-1].update(startNs=1200*10**6), lambda rs: rs[-1].update(argv=["foreign"]),
                     lambda rs: rs[3].update(argv=rs[4]["argv"]), lambda rs: rs.pop(1)]:
            self.receipt = deepcopy(original)
            edit(self.receipt["steps"])
            self.reseal()
            with self.assertRaises(ValueError):
                self.check()

    def test_resealed_files(self):
        for rel, payload in [("stdout", b"verified A, 6 claims\n"), ("stderr", b"warning"),
                             ("project/packages/A/bundle.json", b"{}"), ("setup/create-A/stdout", b""),
                             ("build/verified.json", b"[]"), ("project/extra", b"extra"),
                             ("occurrences.stderr", b"diagnostic")]:
            self.fixture("install-a")
            (self.folder / rel).write_bytes(payload)
            self.reseal()
            with self.assertRaises(ValueError):
                self.check()

    def test_wrong_observations(self):
        self.fixture()
        path = self.folder / "occurrences.json"
        original = b.c.read(path)
        for edit in [lambda r: r.update(ordinaryCredits=1), lambda r: r.update(target="A"),
                     lambda r: r["modules"].reverse(), lambda r: r["claims"].pop("Combined.exactBA"),
                     lambda r: r["claims"]["InvokeCases.CombinedAB.caller"].__setitem__(2, "link")]:
            obj = deepcopy(original)
            edit(obj)
            write(path, obj)
            self.reseal()
            with self.assertRaises(ValueError):
                self.check()

    def test_drift(self):
        self.fixture("install-b")
        file = self.bundles["B"]["files"][0]
        self.src["files"][file[0]]["sha256"] = file[1] = "e"*64
        with self.assertRaisesRegex(ValueError, "reviewed results"):
            self.check()

    def test_dangling_receipt(self):
        self.fixture("install-b")
        self.before["sha256"] = "9"*64
        with self.assertRaises(ValueError):
            self.check()


class Catalog(unittest.TestCase):
    def test_current_recipes(self):
        with patch.object(subprocess, "Popen", side_effect=AssertionError("command")):
            bundles = b.c.expectations("Both")
            plans = [bundles[name]["plan"] for name in b.c.GROUPS["Both"]]
            b.c.declarations({path: b.c.ROOT / path for row in bundles.values()
                              for path, _ in row["files"]}, plans)
            self.assertEqual(b.include_orders(plans),
                             {"Pair.clientAB": ["A", "B"], "Pair.clientBA": ["B", "A"]})
            for name, row in bundles.items():
                mod, pin = b.RESULTS[name]
                self.assertEqual(dict(row["files"])["tests/framework/clients/" + mod + ".lean"], pin)
            for case, readings in b.NORMAL.items():
                plan = bundles[b.ORDER[case][-1]]["plan"]
                defs = {unit["decl"] for unit in plan["translations"]}
                for theorem, program, _ in readings:
                    self.assertIn(theorem, plan["roots"])
                    self.assertIn(program, defs)


if __name__ == "__main__":
    unittest.main()
