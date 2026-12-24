"""Exercise the new descriptor and reader on invented files. Never run a child."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_current_build as b

REVIEW = "d"*64
OBJECT = b"olean\x04\x014.37.1\0synthetic"
MOD = "Theseus/Framework/Small.lean"


def put(path, data=b"fixture", execute=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    path.chmod(0o755 if execute else 0o644)
    return b.digest(path)


class Build(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("no subprocess")))
        self.enterContext(patch.object(b.snap, "git", side_effect=AssertionError("no Git")))
        base = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        root = self.root = base / "src"
        out = self.out = base / "run"
        folder = self.folder = out / b.OUTPUT
        self.enterContext(patch.object(b.snap, "ROOT", root))
        self.enterContext(patch.object(b, "__file__", str(root / b.SELF)))
        self.enterContext(patch.object(Path, "cwd", return_value=root))
        self.enterContext(patch.dict(b.os.environ, ELAN_HOME=str(base), LEAN_PATH="bad", THESEUS="wrong"))
        self.enterContext(patch.object(b.sys, "executable", str(base / "python")))
        for tool in [base / "python", *(b.prefix() / "bin" / t for t in ("lake", "lean", "sha256sum"))]:
            put(tool, execute=True)
        files = {}
        self.src = dict(commit="c"*40, tree="e"*40, files=files)

        def source(name, data=b"source"):
            pin = put(root / name, data)
            files[name] = dict(sha256=pin, mode="100644", bytes=len(data), blob="a"*40)
            return pin

        launch = "verification/deterministic/baseline-policy.json"
        pin = source(launch, b.snap.encoded(dict(plan_sha256="4"*64)))
        self.enterContext(patch.object(b.coverage, "LAUNCH", pin))
        self.enterContext(patch.object(b.coverage, "policies", return_value=(
            b.coverage.read(root / launch, pin), None, None)))
        self.enterContext(patch.object(b.snap, "POLICIES", {launch: pin}))
        self.enterContext(patch.object(b.snap, "CLIENT", []))
        self.enterContext(patch.object(b.snap, "CLIENT_PIN", b.coverage.digest(b"")))
        self.enterContext(patch.object(b.snap, "LOGIC_ROOTS", {MOD}))
        for name in b.READERS + ["Main.lean", "Theseus.lean", "lakefile.toml"]:
            source(name)
        source("lean-toolchain", b.LEAN.encode())
        packages = [dict(name=n, rev=r, subDir="Iris" if n == "iris" else None) for n, r in b.PINS.items()]
        source("lake-manifest.json", b.snap.encoded(dict(packagesDir=".lake/packages", packages=packages)))
        source(b.snap.VERSION, (source(MOD) + "  " + MOD + "\n").encode())
        checks = dict(logicEntries=1, publicPolicies={launch: pin}, publicClient=b.coverage.digest(b""))
        self.plan = dict(schema=b.snap.SCHEMA, kind="git-objects", source=self.src, count=len(files),
                         checks=checks, sourceSha256=b.canonical_digest(self.src))
        self.job = b.bind(out, self.src, b.reservation(self.src), True)
        pristine = dict(self.plan, kind="prebuild-disk", permissions={p:"0644" for p in files})
        put(folder / "prebuild.json", b.snap.encoded(pristine))
        for p in packages:
            (root / ".lake/packages" / p["name"] / (p["subDir"] or "")).mkdir(parents=True)
        self.inputs = b.preflight(folder, self.src)
        self.logs = []
        (folder / "tmp").mkdir()
        for i, step in enumerate(b.steps(folder)):
            (folder / f"regressions-{i}").mkdir()
            log = put(folder / step["log"], b"fixture" if i < 2 else b"")
            self.logs.append(dict(**step, startNs=10+i*10, endNs=19+i*10, peakKiB=1, exit=0, sha256=log))
        put(folder / "commands.json", b.snap.encoded(self.logs))
        for n, path in b.dependency_roots().items():
            put(path / ".lake/build/lib/lean" / (n + ".olean"), OBJECT)
        lib = self.lib = root / ".lake/build/lib/lean"
        objects = {name: put(lib / name, OBJECT) for name in ["Main.olean", "Theseus.olean",
                    "Theseus/Framework/Small.olean", "Theseus/Framework/Small.olean.private", "Main.trace"]}
        cli = put(root / b.CLI, b"tool", True)
        put(folder / "theseus", b"tool", True)
        build = dict(tools={**b.tools(), str(root / b.CLI): cli}, projectObjects=len(objects),
                     objectsSha256=b.canonical_digest(objects))
        self.registry = dict(revision=self.src["commit"], tree=self.src["tree"], start=51,
                             planSha256=b.canonical_digest(self.plan), context=dict(build=build))
        self.receipt = b.supervisor(folder, self.src, self.job, REVIEW, 1, 50, 2, 9, self.inputs)
        self.seal()

    def seal(self):
        row = self.receipt
        row["commands"] = put(self.folder / "commands.json", b.snap.encoded(self.logs))
        self.before = {k: row[k] for k in ("command", "startNs", "endNs", "exit")}
        self.before["sha256"] = put(self.folder / "receipt.json", b.snap.encoded(row))

    def verify(self):
        return b.check(self.out, self.src, self.job, REVIEW, self.before, self.registry)

    def test_gate(self):
        self.assertEqual(self.job["argv"], ["lake", "--no-cache", "build", "theseus", "Theseus"])
        self.assertEqual(self.logs[0]["argv"], ["lake", "--no-cache", "build", "Iris"])
        self.assertEqual(self.logs[2]["argv"], ["sha256sum", "-c", "--quiet", "docs/LogicVersion.sha256"])
        self.assertNotIn("THESEUS", self.job["env"])
        self.assertNotIn("LEAN_PATH", self.job["env"])
        result = self.verify()
        self.assertEqual(result["build"], self.registry["context"]["build"])
        self.assertEqual(result["result"]["cli_sha256"], b.digest(self.folder / "theseus"))
        self.assertFalse(result["acceptance"])

    def test_descriptor(self):
        original = deepcopy(self.job)
        for f, value in [("condition","bogus"), ("policy", "1"*64), ("revision", "0"*40), ("lane","parallel"),
                         ("argv",["lake","build"]), ("env",{}), ("keys",["other"]), ("output","other")]:
            self.job = dict(original, **{f:value})
            with self.assertRaises(ValueError):
                self.verify()
        with self.assertRaisesRegex(ValueError, "reused"):
            b.bind(self.out, self.src, b.reservation(self.src), True)

    def test_preflight_and_input(self):
        with self.assertRaisesRegex(ValueError, "existing build products"):
            b.preflight(self.folder, self.src)
        self.receipt["preflight"]["inputs"]["preexistingProducts"] = ["Main.olean"]
        self.seal()
        with self.assertRaisesRegex(ValueError, "build receipt"):
            self.verify()
        put(self.folder / "prebuild.json", b.snap.encoded(self.plan))
        with self.assertRaisesRegex(ValueError, "prebuild disk"):
            self.verify()

    def test_raw_commands(self):
        original = deepcopy(self.logs)
        for edit in [lambda rows: rows.pop(0), lambda rows: rows.reverse(),
                     lambda rows: rows[0].update(argv=["lake", "build", "Iris"]),
                     lambda rows: rows[1].update(startNs=18), lambda rows: rows[0].update(startNs=8),
                     lambda rows: rows[2].update(exit=False), lambda rows: rows[1].update(peakKiB=-1),
                     lambda rows: rows[1]["env"].update(LEAN_PATH="/other")]:
            self.logs = deepcopy(original)
            edit(self.logs)
            self.seal()
            with self.assertRaises(ValueError):
                self.verify()

    def test_raw_logs(self):
        path = self.folder / "002.log"
        self.logs[2]["sha256"] = put(path, b"failure")
        self.seal()
        with self.assertRaisesRegex(ValueError, "diagnostics"):
            self.verify()

    def test_barrier(self):
        self.registry["start"] = 49
        with self.assertRaisesRegex(ValueError, "before registry"):
            self.verify()
        self.registry["start"] = 55
        self.registry["context"]["build"]["objectsSha256"] = "e"*64
        with self.assertRaisesRegex(ValueError, "registry build"):
            self.verify()

    def test_drift(self):
        for path in [self.lib / "Main.trace", self.lib / "Theseus/Framework/Small.olean.private",
                     b.dependency_roots()["iris"] / ".lake/build/lib/lean/iris.olean",
                     self.root / MOD, self.folder / "theseus", self.folder / "000.log"]:
            old = path.read_bytes()
            path.write_bytes(old + b"extra")
            with self.assertRaises(ValueError):
                self.verify()
            path.write_bytes(old)

    def test_object_header(self):
        put(self.lib / "Main.olean", OBJECT.replace(b"\x04", b"\x03"))
        with self.assertRaisesRegex(ValueError, "object Main.olean"):
            self.verify()

    def test_modules(self):
        path = self.lib / "Hidden.olean"
        put(path, OBJECT)
        with self.assertRaisesRegex(ValueError, "untracked project"):
            self.verify()
        path.unlink()
        (self.lib / "Theseus/Framework/Small.olean").unlink()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
