"""Synthetic comparison assembly. Never draw inputs, launch processes or load generated code."""
from collections import Counter
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import framework_groups as groups
import framework_selected_parts as selected
from predecessor import digest, read, require, same


FAMILIES = dict(scalar=("reference", "branch", "framed", "loop"), guard=("guard",),
                reverse=("reverse",), selected=tuple(selected.COUNTS), search=("search",), fifo=("fifo",))
COUNTS = dict(reference=17, branch=18, framed=17, loop=19, guard=17, reverse=20, search=23, fifo=21,
              **selected.COUNTS)


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def campaign():
    """Use the pinned check_or_run, check_rows, combine and durations with inert dependencies."""
    script = Path(groups.CAMPAIGN)
    same(digest(script), groups.SCRIPT, "comparison test driver")
    spec = spec_from_file_location("synthetic_comparison", script)
    c = module_from_spec(spec)
    stubs = dict(comparison_cases=SimpleNamespace(DENOMINATORS=COUNTS, spec_hash=None),
                 comparison_validation=SimpleNamespace(read=read, regenerate=None, require=require, same=same),
                 proof_campaign=SimpleNamespace(ROOT=None, draws=None),
                 source_views=SimpleNamespace(digest=None, write=write))
    with patch.dict(sys.modules, stubs):
        spec.loader.exec_module(c)
    return c


def report(group, counts, full):
    rows, budget = [], Counter()
    for family in FAMILIES[group]:
        for i in range(counts[family]):
            row = dict(family=family, origin="draw", point=f"synthetic:{i}", audited=7, wall_s=1+i/100,
                       source_sha256=f"source-{family}-{i}", spec_sha256="oracle", structure_sha256="shape",
                       controls=3 if group == "selected" else ["probe"])
            automatic = family not in ("mini", "dynamic", "refarray")
            if group == "guard":
                row.update(cut_class="assisted", body_class="assisted", first=dict(caller=True, client=True))
            elif group == "scalar":
                row.update(body_class="annotated" if family == "loop" else "specification-only",
                           first=dict(caller=True, implementation=True))
                if family == "loop":
                    row["first"]["increment"] = True
            else:
                row["automatic_client"] = automatic
            if family == "fifo":
                row.update(schedules=1+int(i < 13), complete_search=i < 4)
            rows.append(row)
            budget.update(controls=3 if group == "selected" else 1, audited=7,
                          automatic_clients=int(automatic), automatic_bodies=int(group == "scalar"),
                          annotated_bodies=int(family == "loop"), callback_bodies=int(family == "loop"),
                          assisted_bodies=int(group in ("guard", "reverse")), assisted_cuts=int(group == "guard"),
                          complete_searches=int(row.get("complete_search", True)), schedules=row.get("schedules", 0))
    return dict(records=rows, planned=len(rows), passed=len(rows), native=4*len(rows),
                complete_frozen=full, **budget)


def checkout(path):
    (path / "fuzz").mkdir(parents=True)
    (path / groups.CAMPAIGN).write_bytes(Path(groups.CAMPAIGN).read_bytes())
    (path / "lean-toolchain").write_bytes(b"synthetic")


def leaf(out, key, argv, cli, settings, names, fresh, point):
    src, work = out / "current", out / "tmp/theseus-test"
    checkout(src)
    (work / "regressions").mkdir(parents=True)
    (work / "theseus").write_bytes(cli.read_bytes())
    write(work / "versions.json", {})
    options = dict(settings, EPHYRA_REGRESSIONS_DIR=str(out / "regressions-0"), TMPDIR=str(work.parent),
                   THESEUS=str(cli))
    (out / "000.log").write_text(str(work) + "\n")
    write(out / "commands.json", [dict(argv=argv, cwd=str(src), settings=options, code=0, log="000.log",
                                      started=1.0, wall_s=1.4)])
    family = key.removeprefix("selected-")
    split = key.startswith("selected-")
    rows = []
    for name in (names[family] if split else ["case"]):
        case = work / name
        case.mkdir()
        (case / "lean-toolchain").symlink_to(src / "lean-toolchain")
        (case / "case.cpp").write_text("fixture")
        row = dict(case=dict(family=family), source=digest(case / "case.cpp"))
        rows.append(row)
        write(case / "selection.json", dict(row, stage="pass"))
    if split:
        write(work / "summary.json", dict(selection=dict(family=[family], direct=fresh, frozen=not fresh,
                                                        point=point),
                                         planned=rows, passed=names[family], failed=[], settings=settings))
    return out


class Assembly(unittest.TestCase):
    def prepare(self, fresh, pilot):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        c = campaign()
        c.ROOT = root / "current"
        checkout(c.ROOT)
        build = root / "build"
        build.mkdir()
        cli = build / "theseus"
        cli.write_bytes(b"fixture")
        self.out = root / "merged"
        self.out.mkdir()
        seed, tests = (groups.FRESH, 6) if fresh else (None, None)
        point = groups.PILOT if pilot else None
        names, env = selected.layout(seed, tests, point)
        jobs = groups.descriptors(fresh, pilot)
        self.assertEqual(len(jobs), 13)
        self.assertEqual(groups.env(fresh), env)
        self.leaves = {k: leaf(root / k, k, cmd, cli, env, names, fresh, point)
                       for k, cmd in reversed(list(jobs.items()))}
        counts = {k: 6 if fresh else 1 if pilot else n for k, n in COUNTS.items()}
        reports = {g: report(g, counts, not (fresh or pilot)) for g in FAMILIES}
        wanted = [(r["family"], r["point"], r["origin"], *(r[k] for k in c.HASHES))
                  for group in reports.values() for r in group["records"]]
        calls, validations = [], []

        def validate(group, work, s, t):
            self.assertEqual((s, t), (seed, tests))
            validations.append(group)
            return reports[group]

        def expected(s, t, p):
            self.assertEqual((s, t, p), (seed, tests, point))
            return wanted

        def cargo(cmd, **kw):
            self.assertEqual(cmd, ["cargo", "build", "--manifest-path", "fuzz/Cargo.toml",
                                   "--locked", "--example", "proofs"])
            self.assertEqual(kw["cwd"], c.ROOT)
            self.assertTrue(kw["check"])
            self.assertEqual(kw["env"]["LEAN_NUM_THREADS"], "1")
            self.assertEqual({k: v for k, v in kw["env"].items() if k.startswith("EPHYRA_")}, env)

        def call(*argv):
            index = len(calls)
            log = self.out / f"{index:03}.log"
            calls.append(argv)
            if step.replay:
                return log
            with log.open("x") as stream, redirect_stdout(stream):
                if not index:
                    self.assertEqual(argv[3], "reports")
                    groups.reports(c, self.out / "campaign", fresh, pilot)
                else:
                    self.assertEqual(argv[:4], ("python3", "-B", groups.CAMPAIGN, "check"))
                    data = c.check_or_run(self.out / "campaign", seed, tests, point, False)
                    print(json.dumps({k: v for k, v in data.items() if k != "parts"}, sort_keys=True, indent=2))
            return log

        c.inputs, c.validate, c.expected, c.manifest = lambda: {"fixture": True}, validate, expected, lambda: wanted
        plan = SimpleNamespace(PY=["python3", "-B"], FRESH=seed if fresh else groups.FRESH,
                               GROUPS=list(FAMILIES), DENOMINATORS=COUNTS,
                               one_dir=lambda p: next(f for f in p.iterdir() if f.is_dir()),
                               proof_origin=lambda s, b, w: same(digest(w / "theseus"), digest(cli), "CLI"))
        step = SimpleNamespace(P=plan, done={"current-build": build}, out=self.out, src=c.ROOT,
                               replay=False, call=call)

        def replay():
            calls.clear()
            return groups.assemble(step, fresh, self.leaves, pilot)

        with patch.dict(os.environ, dict(THESEUS=str(cli)), clear=True), \
                patch.object(groups.subprocess, "run", side_effect=cargo) as mocked:
            result = groups.assemble(step, fresh, self.leaves, pilot)
            checked = list(calls)
            step.replay = True
            self.assertEqual(replay(), result)
            self.assertEqual(calls, checked)
            self.assertEqual(mocked.call_count, 2)
        self.assertEqual(validations, list(FAMILIES)*2)
        self.assertEqual(result["planned"], 96 if fresh else 16 if pilot else 309)
        logical = read(self.out / "campaign/selected/command.json")
        self.assertTrue(logical["logical_only"])
        self.assertEqual(len(logical["workers"]), 8)
        return replay

    def test_full(self):
        self.prepare(False, False)

    def test_direct(self):
        self.prepare(True, False)
        with self.assertRaises(ValueError):
            groups.descriptors(True, True)

    def test_pilot_and_corruption(self):
        replay = self.prepare(False, True)
        for file in ("campaign/guard/theseus-test/case/case.cpp", "campaign/selected/run.log",
                     "campaign/selected/command.json", "campaign/reverse/report.json", "001.log"):
            path = self.out / file
            previous = path.read_bytes()
            path.write_bytes(previous + b"\n")
            with self.subTest(file=file), self.assertRaises(ValueError):
                replay()
            path.write_bytes(previous)
        link = self.leaves["guard"] / "tmp/theseus-test/case/lean-toolchain"
        previous = link.readlink()
        link.unlink()
        link.symlink_to(self.leaves["fifo"] / "current/lean-toolchain")
        with self.assertRaises(ValueError):
            replay()
        link.unlink()
        link.symlink_to(previous)
        removed = self.leaves.pop("scalar")
        with self.assertRaises(ValueError):
            replay()
        self.leaves["scalar"] = removed
        path = self.leaves["guard"] / "commands.json"
        data = read(path)
        for options in (dict(code=1), dict(argv=["wrong"]),
                        dict(settings=dict(data[0]["settings"], EPHYRA_REPLAY="changed"))):
            write(path, [dict(data[0], **options)])
            with self.assertRaises(ValueError):
                replay()


if __name__ == "__main__":
    unittest.main()
