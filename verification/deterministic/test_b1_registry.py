"""Synthetic Git and project files. No project command, compiler or snapshot query."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_registry as m

APP = "Theseus/Applications/Use.lean"
CORE = "Theseus/Framework.lean"
CLI = ".lake/build/bin/theseus"
OBJ = ".lake/build/lib/lean/Theseus/Applications/Use.olean"
REG = "application_registrations_and_labels"
SITES = "procedural_registrations"
git = m.git


def pretty(record):
    return (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()


def put(path, raw=b"test", executable=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    if executable:
        path.chmod(0o755)


class TestRegistry(unittest.TestCase):
    def setUp(self):
        base = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.root, self.review, self.out = base / "src", base / "expect.json", base / "out"
        files = {}
        for p in m.BASE | m.VERIFIER | m.PROTOCOL | {m.SELF, git.SELF, APP, CORE, "Theseus/Aux.lean",
                                                    "verification/SurfaceFixtures.tsv"}:
            data = b"test" if p == "lean-toolchain" else p.encode()
            if p == APP:
                data = b'instance : Foo := exampleValue\n-- initialize skipped\n\ninstance : Bar := value\n'
            put(self.root / p, data)
            files[p] = dict(mode="100644", sha256=m.hash_bytes(data))
        put(self.root / CLI, executable=True)
        put(self.root / OBJ)
        put(self.root / ".lake/build/lib/lean/Theseus/Framework.olean")
        for name in ("lake", "lean", "python"):
            put(base / "toolchains/test/bin" / name, executable=True)
        plan = dict(schema=git.SCHEMA, kind="git-objects", source=dict(commit="1" * 40, tree="2" * 40,
                                                                      files=files))
        self.plan_pin = m.hash_bytes(git.encoded(plan))
        self.enterContext(patch.object(git, "ROOT", self.root))
        self.enterContext(patch.object(git, "git", side_effect=AssertionError("no Git")))
        self.enterContext(patch.object(git, "head", return_value=("1" * 40, "2" * 40)))
        self.roster = self.enterContext(patch.object(git, "roster", return_value=plan))
        self.enterContext(patch.object(m, "machine", return_value=dict(cores=2)))
        self.enterContext(patch.object(m.sys, "executable", str(base / "toolchains/test/bin/python")))
        self.enterContext(patch.dict(m.os.environ, ELAN_HOME=str(base), LEAN_PATH="/wrong",
                                     THESEUS_PROJECT="/wrong"))
        self.enterContext(patch.object(m.surface, "query", side_effect=AssertionError("no Lean")))
        self.proc = self.enterContext(patch.object(m.subprocess, "run", side_effect=self.fake))
        self.report = dict(comparison_limits=dict(lean_threads=1, heartbeats=25_000_000, seconds=240),
                           public_invocations=2, direct_declarations=3,
                           application_registrations_and_labels={"cpp_rule": ["A", "B"]},
                           procedural_registrations={"Theseus.Applications.Use": [1, 4]})
        for name, paths in dict(framework={CORE}, other_lean_and_pins=m.BASE | {"Theseus/Aux.lean"},
                                development_applications={APP}, verifier=m.VERIFIER, protocol=m.PROTOCOL).items():
            mapping = {p: files[p]["sha256"] for p in paths}
            self.report[name] = dict(files=len(paths), sha256=m.surface.fingerprint(mapping))
        self.stdout, self.stderr, self.code = pretty(self.report), b"", 0
        put(self.review, self.stdout)
        self.review_pin = m.hash_bytes(self.stdout)

    def fake(self, argv, *, cwd, env, stdout, stderr, stdin):
        self.assertEqual(cwd, self.root.as_posix())
        self.assertEqual(argv[-1], "scripts/framework_snapshot.py")
        self.assertNotIn("--check", argv)
        self.assertNotIn("LEAN_PATH", env)
        self.assertNotIn("THESEUS_PROJECT", env)
        stdout.write(self.stdout)
        stderr.write(self.stderr)
        return SimpleNamespace(returncode=self.code)

    def stage(self, pin=None):
        return m.stage(self.out, self.review, self.plan_pin, self.review_pin, pin)

    def test_command_and_readback(self):
        seal = self.stage()
        self.assertEqual(self.stage(seal), seal)
        self.proc.assert_called_once()
        self.assertTrue(all(c.args == (False,) for c in self.roster.call_args_list))
        with self.assertRaises(FileExistsError):
            self.stage()
        with self.assertRaisesRegex(ValueError, "receipt pin"):
            self.stage("a" * 64)
        put(self.out / "extra")
        with self.assertRaisesRegex(ValueError, "inventory"):
            self.stage(seal)

    def test_review_and_plan(self):
        self.plan_pin = "a" * 64
        with self.assertRaisesRegex(ValueError, "Git plan"):
            self.stage()
        plan = self.roster.return_value
        plan["kind"] = "prebuild-disk"
        self.plan_pin = m.hash_bytes(git.encoded(plan))
        with self.assertRaisesRegex(ValueError, "Git plan"):
            self.stage()
        plan["kind"] = "git-objects"
        self.plan_pin = m.hash_bytes(git.encoded(plan))
        put(self.review, b"other")
        with self.assertRaisesRegex(ValueError, "review pin"):
            self.stage()
        for key, value in [("protocol", {}), ("framework", {}), ("comparison_limits", {}),
                           ("public_invocations", True), (REG, {}), (SITES, {"x": [0]})]:
            put(self.review, pretty({**self.report, key: value}))
            self.review_pin = m.digest(self.review)
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.stage()
        self.proc.assert_not_called()

    def test_consistent_output_drift(self):
        for i, (key, value) in enumerate([(REG, {"cpp_rule": ["A", "X"]}), (SITES, {"Use": [1]}),
                                           ("public_invocations", 3), ("extra", 0)]):
            self.stdout = pretty({**self.report, key: value})
            self.out = self.out.with_name(str(i))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "differs"):
                self.stage()
            self.assertTrue((self.out / "receipt.json").exists())

    def test_wrong_command_result(self):
        for i, (code, stdout, stderr) in enumerate([(1, self.stdout, b""), (0, b"Matched the source\n", b""),
                                                   (0, self.stdout, b"warning"), (0, self.stdout * 2, b"")]):
            self.code, self.stdout, self.stderr = code, stdout, stderr
            self.out = self.out.with_name(str(i))
            with self.subTest(i=i), self.assertRaises(ValueError):
                self.stage()

    def test_resealed_command(self):
        self.stage()
        path = self.out / "receipt.json"
        data = json.loads(path.read_bytes())
        for field in ("argv", "env", "build", "machine"):
            altered = deepcopy(data)
            altered["context"][field] = {}
            put(path, git.encoded(altered))
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "command evidence"):
                self.stage(m.digest(path))
        put(path, git.encoded(data))
        put(self.out / "stdout", b"different")
        with self.assertRaisesRegex(ValueError, "command evidence"):
            self.stage(m.digest(path))
        self.proc.assert_called_once()

    def test_changed_build(self):
        pin = self.stage()
        for name in [APP, CLI, OBJ, "tests/framework/Extra.lean", ".lake/build/lib/lean/Other.olean"]:
            path = self.root / name
            original = path.read_bytes() if path.exists() else None
            put(path, b"other")
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.stage(pin)
            if original:
                put(path, original)
            else:
                path.unlink()
        (self.root / APP).chmod(0o755)
        with self.assertRaisesRegex(ValueError, "worktree drift"):
            self.stage(pin)
        (self.root / APP).chmod(0o644)
        (self.root / OBJ).unlink()
        with self.assertRaisesRegex(ValueError, "incomplete built"):
            self.stage(pin)
        self.proc.assert_called_once()

    def test_unreviewed_procedure(self):
        raw = b'syntax "go" : term\n'
        put(self.root / APP, raw)
        with self.assertRaisesRegex(ValueError, "review procedure hooks"):
            m.procedural_sites({APP: dict(sha256=m.hash_bytes(raw))}, {APP})
        self.proc.assert_not_called()

    def test_location_and_uniqueness(self):
        for key, value in [(SITES, {"Theseus.Applications.Use": [1, 3]}),
                           (SITES, {"Theseus.Applications.Use": [1, 1, 4]}),
                           (REG, {"cpp_rule": ["A", "A"]})]:
            put(self.review, pretty({**self.report, key: value}))
            self.review_pin = m.digest(self.review)
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.stage()
        self.proc.assert_not_called()

    def test_untracked_inputs_before_observation(self):
        for name in ["scripts/aux/__init__.py", "scripts/framework_measure.pyc",
                     "scripts/test.so", ".lake/build/lib/lean/Foreign.olean.private"]:
            path = self.root / name
            put(path)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "untracked"):
                self.stage()
            path.unlink()
        self.proc.assert_not_called()

    def test_library_link(self):
        lib = self.root / ".lake/build/lib/lean"
        (lib / "Shadow").symlink_to(lib / "Theseus", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "indirect library"):
            self.stage()
        self.proc.assert_not_called()

    def test_drift_while_running(self):
        m.machine.side_effect = [dict(cores=2), dict(cores=3)]
        with self.assertRaisesRegex(ValueError, "command evidence"):
            self.stage()
        m.machine.side_effect = None
        with self.assertRaisesRegex(ValueError, "command evidence"):
            self.stage(m.digest(self.out / "receipt.json"))
        self.proc.assert_called_once()


if __name__ == "__main__":
    unittest.main()
