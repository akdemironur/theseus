"""Exercise real package boundary checks with synthetic child and SDK observations."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
with patch.object(subprocess, "Popen", side_effect=AssertionError("process")):
    import b1_consumers as b
    import plain_lake as kit

p, c, w = b.packages, b.c, b.w
PIN = "b" * 64


class Consumer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        guard = patch.object(subprocess, "Popen", side_effect=AssertionError("process"))
        guard.start()
        cls.addClassCleanup(guard.stop)
        matrix = p.coverage.policies()[1]
        row, = [r for r in matrix["rows"] if r["id"] == "packages"]
        cls.slots = list(p.coverage.slots(dict(matrix, rows=[row]), []))
        cls.bundles = c.expectations("Both")
        files = [b.SELF, p.SELF, b.sdk.SELF, w.SELF, b.plain.SELF, b.plain.GEN,
                 w.AUDIT/"check.py", w.AUDIT/"occurrences.py", w.AUDIT/"Occurrences.lean"]
        for name, bundle in cls.bundles.items():
            files.append(p.BASE/"packages"/(name+".json"))
            files.extend(f for f,_ in bundle["files"]+bundle["pins"])
        cls.src = dict(commit="a"*40, files={str(f):dict(sha256=b.digest(w.ROOT/f)) for f in files})

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        for mod in (b.plain, b.sdk):
            self.enterContext(patch.object(mod, "check_sdk", return_value=PIN))
        for mod in (b.plain, p):
            self.enterContext(patch.object(mod, "results", return_value={}))
        self.select()

    def select(self, case="install-ba", arm="source-package"):
        self.calls = []
        self.slot, = [s for s in self.slots if s["case"] == case and s["arm"] == arm]
        mod = p if arm == "source-package" else b.plain
        self.job = mod.bind(self.root, self.src, self.slot, True)
        self.folder = self.root / self.job["output"]

    def produce(self, after=lambda _: 0):
        def drive(step, out, err):
            name = step["name"]
            self.calls.append(name)
            self.assertEqual(step["producer"], name.startswith("create-") or name == "prepare")
            self.assertEqual(step["producer"], step["cwd"] == str(w.ROOT))
            out.write((self.reply(name)+"\n").encode())
            return after(name)
        return b.produce(self.root, self.src, self.slot, self.job, "c"*64, PIN, drive)

    def reply(self, name):
        folder = self.folder
        build, source = folder/"build", folder/"kit"
        if name == "prepare":
            self.pin = kit.prepare(w.ROOT, self.slot["case"], source)
            return self.pin
        if name in ("first", "add"):
            self.item = kit.authenticate(source, self.pin)
            return json.dumps(kit.install(source, self.item, build, name == "add"))
        if name == "verify":
            build.mkdir(exist_ok=True)
            (build/"placeholder").write_bytes(b"fixture")
            if self.slot["arm"] == "plain-lake":
                return json.dumps(dict(case=self.item["case"], coverage=self.item["coverage"],
                    acceptance=False, ordinaryCredits=0), sort_keys=True)
            return "fixture"
        if name == "occurrences":
            return "{}"
        action, label = name.split("-")
        bundle = self.bundles[label]
        path = folder/"bundles"/label
        if action == "create":
            path.mkdir()
            w.write(path/"bundle.json", bundle)
            for f,_ in bundle["files"]:
                target = path/"src"/f
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(w.ROOT/f, target)
            verb = "created"
        else:
            self.assertEqual(action, "install")
            shutil.copytree(path, folder/"project/packages"/label)
            verb = "installed"
        return f"{verb} {label} v1 ({len(bundle['files'])} sources)"

    def test_eight_bindings(self):
        self.assertEqual(len(self.slots), 8)
        for s in self.slots:
            with self.subTest(slot=s["slot"]):
                self.select(s["case"], s["arm"])
                stamp = self.produce()
                self.assertEqual(stamp["sha256"], b.digest(self.folder/"receipt.json"))
                self.assertEqual(self.calls[-2:], ["verify", "occurrences"])
                with self.assertRaises(ValueError):
                    self.produce()

    def test_before_first_install(self):
        def stale(name):
            if name == "create-Both":
                f,_ = self.bundles["B"]["files"][0]
                (self.folder/"bundles/B/src"/f).write_bytes(b"changed")
            return 0
        with self.assertRaises(ValueError):
            self.produce(stale)
        self.assertEqual(self.calls, ["create-B", "create-A", "create-Both"])

    def test_early_installation(self):
        def early(name):
            if name == "install-B":
                shutil.copytree(self.folder/"bundles/A", self.folder/"project/packages/A")
            return 0
        with self.assertRaises(ValueError):
            self.produce(early)
        self.assertEqual(self.calls[-1], "install-B")

    def test_object_in_kit(self):
        self.select("install-ab", "plain-lake")
        def stale(name):
            (self.folder/"kit/Fake.olean").write_bytes(b"unexpected")
            return 0
        with self.assertRaises(ValueError):
            self.produce(stale)
        self.assertEqual(self.calls, ["prepare"])

    def test_client_already_added(self):
        self.select("install-ab", "plain-lake")
        def added(name):
            if name == "first":
                kit.install(self.folder/"kit", self.item, self.folder/"build", True)
            return 0
        with self.assertRaises(ValueError):
            self.produce(added)
        self.assertEqual(self.calls, ["prepare", "first"])

    def test_unapproved_command(self):
        self.job["argv"].append("--other")
        with self.assertRaises(ValueError):
            self.produce()
        self.assertFalse(self.calls)

    def test_wrong_sdk(self):
        b.sdk.check_sdk.return_value = "d"*64
        with self.assertRaises(ValueError):
            self.produce()
        self.assertFalse(self.calls)

    def test_observer_write(self):
        def mutate(name):
            if name == "occurrences":
                (self.folder/"build/placeholder").write_bytes(b"changed")
            return 0
        with self.assertRaises(ValueError):
            self.produce(mutate)
        self.assertFalse((self.folder/"receipt.json").exists())

    def test_failed_command(self):
        with self.assertRaises(ValueError):
            self.produce(lambda _: 1)
        self.assertEqual(c.read(self.folder/"failed.json")["steps"][0]["exit"], 1)
        self.assertEqual(self.calls, ["create-B"])

    def test_timeout(self):
        def timeout(_):
            raise TimeoutError
        with self.assertRaises(TimeoutError):
            self.produce(timeout)
        self.assertEqual(c.read(self.folder/"failed.json")["pending"]["name"], "create-B")
        self.assertFalse((self.folder/"receipt.json").exists())


if __name__ == "__main__":
    unittest.main()
