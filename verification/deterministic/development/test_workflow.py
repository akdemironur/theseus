"""Offline protocol fixtures. No package, git, prover or reader process is started."""
from contextlib import redirect_stderr
from copy import deepcopy
from io import StringIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path.cwd() / "verification/deterministic/package-audit"))
import workflow as gate
from workflow import c

ORDER = """create-A create-B create-Both install-A verify-A install-B verify-B pair-A pair-B pair-Both
inspect verify-Both tool install-tests initial graph-Original-core graph-Original-site graph-Original-replay
prepare relink controls final graph-Edit-core graph-Edit-site graph-Edit-replay rebuild bad
read-A read-B read-Both read-relink read-projected read-test_projected read-bad""".split()
INSTALL = """installed A v1 (21 sources)
installed A v1 (21 sources)
rejected missing dependency B
rejected conflicting declaration Accumulator
rejected conflicting package A
installed B v1 (19 sources)
rejected incompatible version A
rejected missing source dependency examples/deterministic/b/owner.hpp
rejected stale input examples/deterministic/b/owner.hpp
rejected unexpected member src/B.olean
rejected incompatible verifier
rejected invalid source path
rejected invalid module group
rejected invalid package format
installed Both v1 (38 sources)
checked 12 installation controls
"""


def fixtures(w):
    # Only the summaries consumed by the orchestrator. These are deliberately
    # invalid package records that cannot substitute for any real reader input.
    reports = {}
    for target, (claims, modules, count) in gate.SIZES.items():
        jobs = {f"fixture{i}": {} for i in range(count)}
        reports[target] = dict(schema="theseus-package-audit-1", target=target, action="verify",
                               claims=list(range(claims)), replay=list(range(modules)), invocations=jobs)
    data = reports["Both"]
    data.update(inventory={"synthetic": True}, coverage={"synthetic": True})
    for i, provider in enumerate(gate.PROVIDERS):
        data["invocations"][provider] = dict(startMs=i, endMs=i+1, sha256=f"fixture{i}")
        del data["invocations"][f"fixture{i}"]
    reuse = dict(prior=str(w / "check-pair"), avoidedMs=5,
                 objects=[[m, f"fixture{i}"] for i, m in enumerate(gate.PROVIDERS)])
    reports["relink"] = dict(originalInventory=data["inventory"], claims=data["claims"], replay=data["replay"],
        revalidated=gate.PROVIDERS, reuse=reuse, changedSources=[], changedNative=[],
        rebuild=dict(directory=str(w / "rebuilt"), coverage=data["coverage"]),
        controls="prior wrong-order missing-module stale-object inflated-time visible-witness lost-replay duplicate-replay late-recheck".split(),
        invocations=dict(revalidateB=dict(status=dict(elapsedMs=2))))
    reports["projected"] = dict(initialBeforeRelink=True, providerElaborationOmittedMs=5, providerRevalidationMs=2,
        initial=dict(original=dict(providers=deepcopy(reuse))), subsequent=dict(edited=dict(reuse=deepcopy(reuse),
            changedSources=[], changedNative=[], revalidated=gate.PROVIDERS, controlReplay=gate.projected.EXTRA)))
    reports["test_projected"] = dict(schema="theseus-projected-reader-controls-1",
                                     count=53, rejected=gate.projection_controls())
    reports["bad"] = dict(reports=list(range(8)), mismatch="synthetic", invocations={
        **{str(i): {} for i in range(18)}, "Accumulator": dict(status=dict(exit=1))})
    return reports


class Ordered(unittest.TestCase):
    def test_routes(self):
        w = Path("/example/data")
        steps = gate.commands(w, ["/external"])
        self.assertEqual([s["name"] for s in steps], ORDER)
        args = {s["name"]: s["argv"] for s in steps}
        for n, (claims, modules, count) in gate.SIZES.items():
            plans = [c.recipe(m) for m in c.GROUPS[n]]
            c.declarations({s: c.ROOT / s for plan in plans for s in c.sources(plan)}, plans)
            jobs = list(c.schedule(plans, False))
            self.assertEqual(sum(len(p["roots"] + p["controls"]) for p in plans), claims)
            self.assertEqual((len(jobs[-1][3]) - 1, len(jobs)), (modules, count))
        self.assertEqual(args["read-relink"][-4:], ["--portable", str(w / "edited/source"),
                                                    "--rebuilt", str(w / "rebuilt")])
        for name in ("read-projected", "read-test_projected"):
            self.assertEqual(args[name][-7:], [str(w / p) for p in ("pair", "check-pair", "edited", "final")]
                             + ["--initial", str(w / "initial"), "--ordered"])
        self.assertEqual(args["initial"][-3:], [str(w / p) for p in ("pair", "check-pair", "initial")])
        self.assertEqual(args["rebuild"][-4:], ["verify", str(w / "edited/installed"), "Both", str(w / "rebuilt")])
        self.assertEqual(args["read-bad"][-1], str(w / "bad/rejected"))
        for variant, base, build in (("Original", "initial", "check-pair"), ("Edit", "final", "edited/work")):
            for s in steps:
                if s["name"].startswith("graph-" + variant):
                    self.assertEqual(s["env"]["LEAN_PATH"].split(":")[-4:],
                                     [f"{w}/{base}/objects", f"{w}/{build}/proofs", f"{w}/{build}/native", "/external"])
        with self.assertRaisesRegex(ValueError, "dependency replay"):
            gate.dependency_output(w, dict(name="graph-Original-replay"), "replaying ProjectedDependency\n")
        for s in steps:
            if s["name"].startswith("read-"):
                self.assertEqual(s["argv"][:2], [sys.executable, "-IB"])
                self.assertTrue(Path(s["argv"][2]).is_file())
                self.assertEqual(s["outputs"], [])
            elif s["argv"][0] == "bash":
                self.assertTrue(Path(s["argv"][1]).is_file())

    def test_summary_controls(self):
        w = Path("/example/data")
        fixture = fixtures(w)
        self.assertEqual(gate.crosscheck(w, fixture)["omittedMs"], 5)
        for section, field, value in [
            ("A", "claims", []), ("B", "replay", []), ("Both", "inventory", {}),
            ("relink", "controls", []), ("relink", "revalidated", list(reversed(gate.PROVIDERS))),
            ("relink", "rebuild", dict(directory=str(w / "edited/work"), coverage={"synthetic": True})),
            ("projected", "initialBeforeRelink", False), ("projected", "providerElaborationOmittedMs", 8),
            ("projected", "providerRevalidationMs", 3), ("test_projected", "count", 52), ("bad", "reports", [])
        ]:
            with self.subTest(field=field), patch.dict(fixture[section], {field: value}), self.assertRaises(ValueError):
                gate.crosscheck(w, fixture)
        for field, value in (("prior", "/other/check-pair"), ("objects", [])):
            with patch.dict(fixture["relink"]["reuse"], {field: value}), self.assertRaisesRegex(ValueError, "five B"):
                gate.crosscheck(w, fixture)
        with self.assertRaisesRegex(ValueError, "installation controls"):
            gate.install_output(INSTALL.replace("rejected incompatible verifier\n", "").splitlines())
        rejected = fixture["test_projected"]["rejected"]
        with patch.dict(rejected, {"wrong-origin": "timeout"}), self.assertRaisesRegex(ValueError, "projection reason"):
            gate.crosscheck(w, fixture)
        with patch.dict(rejected, {}), self.assertRaisesRegex(ValueError, "projection controls"):
            rejected["extra"] = rejected.pop("wrong-origin")
            gate.crosscheck(w, fixture)
        for field in ("controlReplay", "changedNative", "changedSources", "revalidated"):
            with patch.dict(fixture["projected"]["subsequent"]["edited"], {field: ["other"]}), self.assertRaises(ValueError):
                gate.crosscheck(w, fixture)

    def test_nested(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            jobs = ["nativeReplay", "Accumulator"]
            (root / "nativeReplay").mkdir()
            gate.write(root / "nativeReplay/status.json", dict(startMs=3, endMs=4, elapsedMs=1, exit=0))
            (root / "Accumulator").mkdir()
            p = root / "Accumulator/status.json"
            state = dict(startMs=4, endMs=5, elapsedMs=1, exit=1)
            gate.write(p, state)
            self.assertEqual(gate.nested(root, "bad", jobs, 3000000, 5000000), 2)
            for field, value in (("startMs", 3), ("endMs", 6), ("exit", 0), ("exit", True),
                                 ("elapsedMs", 2), ("elapsedMs", True)):
                p.write_bytes(c.encoded(dict(state, **{field: value})))
                with self.subTest(field=field), self.assertRaises(ValueError):
                    gate.nested(root, "bad", jobs, 3000000, 5000000)
            p.write_bytes(c.encoded(dict(state, startMs=3, elapsedMs=2)))
            with self.assertRaisesRegex(ValueError, "order or interval"):
                gate.nested(root, "bad", jobs, 3000000, 5000000)
            (root / "Accumulator").rename(root / "Other")
            with self.assertRaisesRegex(ValueError, "inner jobs"):
                gate.nested(root, "bad", jobs, 3000000, 5000000)

    def test_capture_failure(self):
        step = dict(name="example", argv=["example"], env={}, outputs=["missing"])
        for failure, code in (("launch", None), ("missing", 0), ("stderr", 0), ("exit", 1)):
            with self.subTest(failure=failure), TemporaryDirectory() as tmp:
                out = Path(tmp).resolve()

                def child(argv, *, stderr, **kwargs):
                    if failure == "launch":
                        raise OSError("launch failed")
                    if failure == "stderr":
                        stderr.write(b"warning")
                    return subprocess.CompletedProcess(argv, code)

                with patch.object(gate.subprocess, "run", side_effect=child), redirect_stderr(StringIO()):
                    with self.assertRaises((ValueError, OSError)):
                        gate.execute(out, dict(steps=[step], environment={}))
                folder = out / "log/example"
                result = c.read(folder / "result.json")
                self.assertEqual(result["exit"], code)
                self.assertTrue(result["error"])
                self.assertLessEqual(result["startNs"], result["endNs"])
                self.assertEqual(result["artifacts"], {})
                for stream in ("stdout", "stderr"):
                    self.assertEqual(result[stream], c.digest(folder / stream))
                self.assertFalse((out / "index.json").exists())

    def test_ledger(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp).resolve()
            data = out / "data"
            plan = dict(steps=gate.commands(data, ["/external"]), revision="fixture", environment={"fixture": "only"})
            docs = fixtures(data)
            used = []
            jobs = gate.schedules()

            def child(argv, *, env, cwd, stdout=None, stderr=None, capture_output=False):
                s, = [s for s in plan["steps"] if s["argv"] == argv]
                name = s["name"]
                used.append(name)
                self.assertEqual(cwd, gate.ROOT)
                self.assertEqual(env, plan["environment"] | s["env"])
                if capture_output:
                    self.assertTrue(name.startswith("read-"))
                raw = b""
                if name.startswith("read-"):
                    raw = c.encoded(docs[name[5:]])
                elif name == "install-tests":
                    raw = INSTALL.encode()
                elif name == "inspect":
                    raw = c.encoded([c.recipe(n) for n in gate.SIZES])
                elif name.startswith("graph-"):
                    if name.endswith("-replay"):
                        raw = "".join("replaying " + m + "\n" for m in argv[2:]).encode()
                    else:
                        mod = Path(argv[-1]).stem
                        if name.endswith("-core"):
                            raw = b"projected AB verified 39 reachable declarations and 40 direct edges\n"
                            roots = ["ProjectedDependency.linked", "DerivedPair.Consumer.caller",
                                     "DerivedPair.Consumer.installed", "DerivedPair.Consumer.safe"]
                        else:
                            roots = [f"ProjectedDependency.{name.split('-')[1]}.source"]
                        raw += "".join(f"'{m}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                                       for m in roots).encode()
                        self.assertEqual(Path(argv[-2]).name, mod + ".olean")
                        Path(argv[-2]).write_bytes(b"olean\0\x004.37.1\0fixture")
                if stdout is not None:
                    stdout.write(raw)
                for rel in ([] if name.startswith("graph-") else s["outputs"]):
                    if rel.startswith("only-"):
                        rel += "/packages/" + rel[-1]
                    (data / rel).mkdir(parents=True, exist_ok=True)
                    (data / rel / "fixture").write_text("synthetic")
                if name == "prepare":
                    for n in gate.SIZES:
                        dest = data / "edited/installed/packages" / n
                        dest.mkdir(parents=True)
                        (dest / "fixture").write_text("synthetic")
                if name in gate.COUNTS:
                    base = data / ("bad/rejected" if name == "bad" else s["outputs"][0])
                    now = gate.time.monotonic_ns() // 1000000
                    for job in jobs[name]:
                        failure = name == "bad" and job == "Accumulator"
                        directory = base / "logs" / job
                        directory.mkdir(parents=True)
                        gate.write(directory / "status.json",
                                   dict(startMs=now, endMs=now, elapsedMs=0, exit=int(failure)))
                return subprocess.CompletedProcess(argv, 0, raw, b"")

            with patch.object(gate.subprocess, "run", side_effect=child):
                with redirect_stderr(StringIO()):
                    gate.execute(out, plan)
                result = gate.verify(out, plan, False)
                self.assertEqual(used, ORDER)
                self.assertIs(result["acceptance"], False)
                gate.write(out / "index.json", result)
                used.clear()
                self.assertEqual(gate.verify(out, plan, True), result)
                self.assertEqual(used, ORDER[-7:])
                with patch.dict(docs["A"], claims=[]), self.assertRaisesRegex(ValueError, "reconstructed report"):
                    gate.verify(out, plan, True)
                with self.assertRaisesRegex(ValueError, "revision"):
                    gate.verify(out, dict(plan, revision="other"), True)
                for name, field, value in (("initial", "exit", False), ("prepare", "startNs", 1),
                                           ("relink", "command", {}), ("bad", "exit", 1)):
                    p = out / "log" / name / "result.json"
                    saved = p.read_bytes()
                    p.write_bytes(c.encoded(dict(c.read(p), **{field: value})))
                    with self.subTest(name=name), self.assertRaises(ValueError):
                        gate.verify(out, plan, True)
                    p.write_bytes(saved)
                p = data / "edited/work/fixture"
                p.write_text("changed")
                with self.assertRaisesRegex(ValueError, "stage relink"):
                    gate.verify(out, plan, True)
                p.write_text("synthetic")
                for n in ("A", "B"):
                    # Replace the isolated install and its matching receipt together.
                    log = out / "log" / ("install-" + n) / "result.json"
                    saved = log.read_bytes()
                    result = c.read(log)
                    p = data / ("only-" + n) / "packages" / n / "fixture"
                    p.write_text("foreign")
                    result["artifacts"] = gate.output_pins(data, result["command"])
                    log.write_bytes(c.encoded(result))
                    with self.assertRaisesRegex(ValueError, "isolated bundle"):
                        gate.verify(out, plan, True)
                    log.write_bytes(saved)
                    p.write_text("synthetic")
                (data / "extra").mkdir()
                with self.assertRaisesRegex(ValueError, "layout"):
                    gate.verify(out, plan, True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
