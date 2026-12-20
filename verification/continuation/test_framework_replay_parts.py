"""Coordinator controls on synthetic bytes. Mock only Lake output and the two Lean children."""
from argparse import Namespace
from contextlib import redirect_stdout
from copy import deepcopy
import io
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import framework_replay_parts as parts


class Parts(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.src = self.work / "checkout"
        (self.src / "scripts").mkdir(parents=True)
        for name in ("lean-toolchain", "scripts/framework_replay.py", "scripts/ReplayInventory.lean"):
            shutil.copyfile(name, self.src / name)
        self.r = parts.frozen(self.src)
        self.path = str(self.src / ".lake/build/lib/lean")
        self.calls = []
        self.merged = self.work / "merged"
        self.launch()

    def campaign(self, launch, cases):
        self.root = self.work / ("launch" if launch else "framework")
        plan, results = [], []
        for i, (family, point) in enumerate(cases):
            case = dict(family=family, shape=i, n=11+i, k=2)
            folder = self.root / (f"{i:03d}-{family}" if launch else f"{i:03d}")
            folder.mkdir(parents=True)
            (folder / "case.cpp").write_text("// identical synthetic source\n")
            record = dict(case=case, point=point, stage="complete", sha256=self.r.digest(folder / "case.cpp"))
            if launch:
                record.update(kind="edge" if i else "draw", after="pass")
                plan.append([record["kind"], point, case])
                results.append(record)
                self.r.write(folder / "manifest.json", record)
                directory, modules = folder / "after", "Client Audit"
                directory.mkdir()
            else:
                plan.append(dict(case=case, point=point))
                self.r.write(folder / "result.json", record)
                directory, modules = folder, self.r.TARGETS[family]
            self.modules(directory, modules, point)
        if launch:
            self.r.write(self.root / "inputs.json", plan)
            self.r.write(self.root / "results.json", results)
        else:
            provider = self.root / "provider"
            provider.mkdir()
            self.modules(provider, self.r.PROVIDER, "shared")
            self.r.write(self.root / "summary.json", dict(planned=plan, provider=dict(stage="pass")))
        self.names = parts.jobs(self.src, self.root)
        self.partial = {n: self.work / ("parts-" + self.root.name) / n for n in self.names}

    def launch(self):
        self.campaign(True, [("reference", "synthetic"), ("reference", "0")])

    @staticmethod
    def modules(directory, names, tag):
        for name in names.split():
            for suffix in ("lean", "olean"):
                (directory / f"{name}.{suffix}").write_text(f"fixture-{tag}-{name}")

    def invoke(self, log, command, env, args, stages):
        cmd = list(map(str, command))
        self.assertEqual(env["LEAN_NUM_THREADS"], "1")
        self.assertNotIn("LEAN_SRC_PATH", env)
        self.assertEqual((args.seconds, args.rss_mib), (240, 0))
        prefix, rest = env["LEAN_PATH"].split(os.pathsep, 1)
        self.assertEqual(rest, self.path)
        scratch = Path(prefix)
        self.assertEqual(scratch.parent, log.parent)
        modules = cmd[3:] if cmd[0] == "lean" else cmd[2:]
        self.assertEqual(sorted(p.name for p in scratch.iterdir()), [n + ".olean" for n in modules])
        self.calls.append((cmd, [self.r.digest(scratch / (n + ".olean")) for n in modules]))
        if cmd[0] == "lean":
            lines = [f"{m}\t{scratch}/{m}.olean\t10\tInit Theseus.Syntax" for m in modules]
        else:
            lines = [f"replaying {m}" for m in reversed(modules)]
        log.write_text("\n".join(lines) + "\n")
        stages.append(dict(command=cmd, status=0, wall_s=0.0, peak_kib=88, log=log.name,
                           log_sha256=self.r.digest(log)))
        return lines

    def run_parts(self):
        with (patch.object(self.r, "invoke", self.invoke), patch.object(parts, "frozen", return_value=self.r),
              patch.object(self.r.subprocess, "Popen", side_effect=AssertionError("unexpected child")),
              patch.object(self.r.subprocess, "check_output", return_value=self.path + "\n") as lake,
              patch.dict(os.environ, LEAN_SRC_PATH="ignore", LEAN_PATH="ignore", LEAN_NUM_THREADS="9"),
              redirect_stdout(io.StringIO())):
            env = self.r.environment()
            jobs = list(reversed(self.names))
            for name in jobs:
                cmd = parts.command(self.root, name, self.partial[name], env["LEAN_PATH"])
                self.assertEqual(cmd[:3], ["python3", "-B", str(parts.ADAPTER)])
                parts.worker(*cmd[3:])
            lake.assert_called_once()
            self.assertEqual(lake.call_args.args[0], ["lake", "env", "printenv", "LEAN_PATH"])
            self.assertEqual(lake.call_args.kwargs["timeout"], 60)
            return env

    def compare(self):
        env = self.run_parts()
        calls, self.calls = self.calls, []
        # Apply the original, unfiltered replay and full reader to the same generated archive.
        r = self.r
        serial = self.work / "serial"
        serial.mkdir()
        args = Namespace(run=self.root, out=serial, case=None, seconds=240, rss_mib=0)
        original = parts.base(r, self.path)
        with patch.object(r, "invoke", self.invoke), redirect_stdout(io.StringIO()):
            r.cases(args, env, original)
        original["wall_s"] = 1.0
        r.write(serial / "summary.json", original)
        self.assertEqual(r.validated(serial), original)
        self.assertEqual(calls, self.calls[2:] + self.calls[:2])
        reader = parts.Reader(self.src, self.root, self.path)
        for name in reader.names:
            row = reader.checked(name, self.partial[name])
            self.assertEqual(parts.checked(self.src, self.root, name, self.partial[name], self.path), row)
        flipped = dict(reversed(self.partial.items()))
        completed = parts.merge(self.src, self.root, flipped, self.merged, 2.0, self.path)
        self.assertEqual(completed, parts.validate(self.src, self.root, self.partial, self.merged, 2.0, self.path))
        self.assertEqual(completed, r.validated(self.merged))
        self.assertEqual([row["directory"] for row in completed["rows"]], self.names)
        self.assertEqual(original["module_count"], completed["module_count"])
        # Only overall elapsed time and the random isolated inventory paths differ here.
        expected = deepcopy(completed)
        expected["wall_s"] = original["wall_s"]
        for a, b in zip(original["rows"], expected["rows"], strict=True):
            a_log, b_log = a["stages"][0], b["stages"][0]
            b_log["log_sha256"] = a_log["log_sha256"]
            for step in b["stages"]:
                actual = (self.merged / step["log"]).read_bytes()
                self.assertEqual(actual, (flipped[b["directory"]] / step["log"]).read_bytes())
        self.assertEqual(original, expected)
        self.assertRaises(ValueError, parts.merge, self.src, self.root, flipped, self.merged, 2.0, self.path)

    def test_conflicting_names_and_reordered_launch(self):
        self.compare()
        self.assertNotEqual(self.calls[0][1], self.calls[2][1])

    def test_shared_provider(self):
        self.campaign(False, [("guard", "one"), ("guard", "two")])
        self.compare()
        self.assertEqual(len(set(self.calls[0][1]) & set(self.calls[2][1])), len(self.r.PROVIDER.split()))

    def test_singleton(self):
        self.campaign(False, [("queue", "one")])
        self.run_parts()
        row = parts.checked(self.src, self.root, "000", self.partial["000"], self.path)
        self.assertEqual(row["status"], "pass")
        self.assertTrue(self.r.validated(self.partial["000"])["complete"])

    def test_mutations(self):
        self.run_parts()
        r, name = self.r, self.names[0]
        part = self.partial[name]
        file = part / "summary.json"
        initial = r.read(file)
        args = (self.src, self.root, name, part, self.path)
        for key, val in [("planned", 1), ("selected", True), ("mode", "fresh"),
                         ("complete", True), ("input", "other"), ("seconds", 241),
                         ("lean_path", "other"), ("script_sha256", "other"), ("threads", 2),
                         ("toolchain", "other"), ("inspector_sha256", "other"), ("wall_s", -1),
                         ("rows", initial["rows"] * 2), ("failures", ["failed"])]:
            r.write(file, dict(initial, **{key: val}))
            with self.subTest(key=key):
                self.assertRaises(ValueError, parts.checked, *args)
        for key, val in [("command", ["leanchecker", "-v", "Audit"]), ("limit", "time"),
                         ("peak_kib", True), ("log", "other.log"), ("status", False)]:
            changed = deepcopy(initial)
            changed["rows"][0]["stages"][1][key] = val
            r.write(file, changed)
            self.assertRaises(ValueError, parts.checked, *args)
        for step, fragment in [(1, "replaying Client\nreplaying Client\n"),
                               (1, "replaying Audit\n"),
                               (0, "Audit\telsewhere/Audit.olean\t10\tInit\n")]:
            mutated = deepcopy(initial)
            stage = mutated["rows"][0]["stages"][step]
            log = part / stage["log"]
            saved = log.read_bytes()
            log.write_text(fragment)
            stage["log_sha256"] = r.digest(log)
            r.write(file, mutated)
            self.assertRaises(ValueError, parts.checked, *args)
            log.write_bytes(saved)
        r.write(file, initial)
        missing = dict(self.partial)
        del missing[name]
        self.assertRaises(ValueError, parts.merge, self.src, self.root, missing, self.merged, 2.0, self.path)
        wrong = dict(self.partial, **{name: self.partial[self.names[1]]})
        self.assertRaises(ValueError, parts.merge, self.src, self.root, wrong, self.merged, 2.0, self.path)
        self.assertFalse(self.merged.exists())
        parts.merge(self.src, self.root, self.partial, self.merged, 2.0, self.path)
        verify = (self.src, self.root, self.partial, self.merged, 2.0, self.path)
        merged = self.merged / "summary.json"
        changed = r.read(merged)
        changed["rows"].reverse()
        r.write(merged, changed)
        self.assertRaises(ValueError, parts.validate, *verify)
        changed["rows"].reverse()
        r.write(merged, changed)
        parts.validate(*verify)
        obj = self.root / name / "after/Client.olean"
        obj.write_bytes(b"changed definition")
        self.assertRaises(ValueError, parts.validate, *verify)
        obj.unlink()
        self.assertRaises(ValueError, parts.validate, *verify)

    def test_reject_changed_checker_before_loading(self):
        (self.src / "scripts/framework_replay.py").write_text("raise AssertionError()")
        self.assertRaises(ValueError, parts.frozen, self.src)

    def test_interrupted_attempt_is_never_complete(self):
        name = self.names[0]
        part = self.partial[name]
        with (patch.object(parts, "frozen", return_value=self.r),
              patch.object(self.r, "invoke", side_effect=InterruptedError("mock stop")),
              redirect_stdout(io.StringIO())):
            self.assertRaises(ValueError, parts.worker, self.root, name, part, self.path)
        self.assertEqual(self.r.read(part / "summary.json")["failures"], [name])
        self.assertRaises(ValueError, parts.checked, self.src, self.root, name, part, self.path)
        self.assertRaises(ValueError, parts.worker, self.root, name, part, self.path)


if __name__ == "__main__":
    unittest.main()
