"""Tiny synthetic isolation and mutation tests. Never submits a real extension group."""
from contextlib import ExitStack
from hashlib import sha256
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import predecessor
A = predecessor.load(sys.argv.pop(1))
import framework_extension_parts as E


def fake_plan(stage, step):
    if stage != "extension-synthetic":
        raise AssertionError(stage)
    step.call("lake", "env", "printenv", "LEAN_PATH")
    path = step.call(sys.executable, "-B", "-c", """import os, pathlib, json
home = pathlib.Path(os.environ['CARGO_HOME'])
(home / "worker-cache").write_text("private")
print(json.dumps([os.getpgrp(), os.getcwd(), str(home), os.environ['CARGO_NET_OFFLINE']]))""")
    return A.read(path)


class ExtensionParts(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        root = Path(stack.enter_context(TemporaryDirectory())).resolve()
        original = self.original = root / "original"
        src = original / "current"
        self.work = root / "leaf"
        self.work.mkdir()
        for pkg in A.PINS:
            dep = src / ".lake/packages" / pkg
            dep.mkdir(parents=True)
            (dep / "module").write_bytes(b"fixture")
        cli = src / ".lake/build/bin/theseus"
        cli.parent.mkdir(parents=True)
        cli.write_bytes(b"cli")
        (src / "fuzz/target").mkdir(parents=True)
        (src / "fuzz/Cargo.lock").write_text("""[[package]]
name = "theseus-differential"
[[package]]
name = "shim"
version = "1.0"
source = "%s"
checksum = "%s"
""" % (E.SOURCE, sha256(b"fixture").hexdigest()))
        (src / ".git").mkdir()
        (src / ".git/HEAD").write_bytes(b"detached")
        cargo = root / "registry-source"
        idx = cargo / "registry/index" / E.SPARSE
        (idx / ".cache/sh/im").mkdir(parents=True)
        (idx / ".cache/sh/im/shim").write_bytes(b"sparse")
        A.write(idx / "config.json", dict(dl="https://static.crates.io/crates", api="https://crates.io"))
        crate = self.crate = cargo / "registry/cache" / E.SPARSE / "shim-1.0.crate"
        crate.parent.mkdir(parents=True)
        crate.write_bytes(b"fixture")
        (cargo / "credentials.toml").write_bytes(b"do not copy")
        fake_lake = root / "lake"
        fake_lake.write_text('#!/bin/sh\necho "$PWD/.lake/build/lib/lean"\n')
        fake_lake.chmod(0o755)
        env = dict(A.environment(), CARGO_HOME=str(cargo), PATH=str(root)+":"+os.environ["PATH"])
        tree = A.Tree()
        attempts = []
        for i, name in enumerate(("current-build", "ordinary")):
            path = f"{i:03}-{name}"
            folder = original / path
            folder.mkdir()
            (folder / "theseus").write_bytes(cli.read_bytes())
            attempts.append(dict(status="ok", stage=name, path=path, seal=tree.snapshot(folder)))
        state = dict(schema=3, plan={}, revision="synthetic", attempts=attempts, checkout=str(original),
                     machine=dict(env=env, versions={}), sources=[tree.snapshot(src, sources=True)],
                     builds=[tree.snapshot(src)])
        A.write(original / "ledger.json", state)
        stack.enter_context(patch.object(A, "environment", return_value=env))
        stack.enter_context(patch.object(A.plan, "inventory", return_value={}))
        stack.enter_context(patch.object(A.plan, "EXTENSIONS", {"synthetic": []}))
        stack.enter_context(patch.object(A.plan, "execute", side_effect=fake_plan))
        stack.enter_context(patch.object(E, "tools", return_value="/synthetic/lib/lean"))

    def execute(self):
        return E.execute(A, self.original, self.work, "synthetic")

    def replay(self):
        with patch.object(E.subprocess, "Popen", side_effect=AssertionError("spawn during read")):
            return E.execute(A, self.original, self.work, "synthetic", replay=True)

    def test_process_group_and_evidence(self):
        before = A.Tree().snapshot(self.original)
        result = self.execute()
        self.assertEqual(result, [os.getpgrp(), str(self.work / "current"), str(self.work / "cargo"), "true"])
        self.assertFalse((self.work / "cargo/credentials.toml").exists())
        self.assertFalse((self.crate.parents[3] / "worker-cache").exists())
        sealed = A.Tree().snapshot(self.work)
        self.assertEqual(self.replay(), result)
        self.assertEqual(A.Tree().snapshot(self.original), before)
        self.assertEqual(A.Tree().snapshot(self.work), sealed)
        self.assertRaises(ValueError, self.execute)
        self.assertRaises(ValueError, E.execute, A, self.original, self.work, "other")
        path = self.work / "job/commands.json"
        commands = A.read(path)
        self.assertTrue(all(c["settings"]["CARGO_HOME"] == str(self.work / "cargo") for c in commands))
        commands[0]["settings"]["CARGO_HOME"] = "/outside"
        A.write(path, commands)
        self.assertRaises(ValueError, self.replay)

    def test_generated_job(self):
        def run(step):
            self.assertIs(step.P, A.plan)
            path = step.call(sys.executable, "-B", "-c",
                             "import os;print(os.environ['EPHYRA_TESTS'])", EPHYRA_TESTS=3)
            return dict(tests=int(path.read_text()))
        base = A, self.original, self.work, "proof-sample"
        self.assertEqual(E.perform(*base, False, action=run), dict(tests=3))
        with patch.object(E.subprocess, "Popen", side_effect=AssertionError("spawn during check")):
            self.assertEqual(E.perform(*base, True, action=run), dict(tests=3))
            file = self.work / "job/commands.json"
            rows = A.read(file)
            rows[0]["settings"]["EPHYRA_TESTS"] = "1"
            A.write(file, rows)
            self.assertRaisesRegex(ValueError, "changed command", E.perform, *base, True, action=run)

    def test_input_mutation(self):
        self.execute()
        path = self.work / "current/.lake/build/bin/theseus"
        self.assertFalse(path.samefile(self.original / "current/.lake/build/bin/theseus"))
        path.write_bytes(b"changed")
        self.assertRaises(ValueError, self.replay)

    def test_isolation(self):
        os.link(self.crate, self.work / "shared")
        self.assertRaises(ValueError, E.isolated, self.work)
        (self.work / "shared").unlink()
        (self.work / "link").symlink_to(self.crate)
        self.assertRaises(ValueError, E.isolated, self.work)

    def test_bad_archive(self):
        self.crate.write_bytes(b"wrong")
        self.assertRaises(ValueError, self.execute)
        self.assertFalse((self.work / "extension.json").exists())

    def test_forbidden_cargo_settings(self):
        (self.crate.parents[3] / "config.toml").write_text("# unsupported override")
        self.assertRaisesRegex(ValueError, "unsupported local Cargo", self.execute)
        self.assertFalse((self.work / "current").exists())

    def test_ambient_lean_path(self):
        fake = self.work.parent / "lake"
        fake.write_text('#!/bin/sh\necho "$PWD/.lake/build/lib/lean:/foreign"\n')
        self.assertRaisesRegex(ValueError, "nonlocal project import path", self.execute)
        self.assertFalse((self.work / "cargo/worker-cache").exists())

    def test_postcondition_detects_mutated_output(self):
        def mutate(name, step):
            result = fake_plan(name, step)
            (step.src / ".lake/build/extra.olean").write_bytes(b"unplanned")
            return result
        with patch.object(A.plan, "execute", side_effect=mutate):
            self.assertRaisesRegex(ValueError, "Lean outputs", self.execute)
        self.assertFalse((self.work / "extension.json").exists())


if __name__ == "__main__":
    unittest.main()
