"""Synthetic Git transcripts and tiny temporary directories only."""
from contextlib import redirect_stderr
from hashlib import sha1, sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch
import json
import os
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_snapshot as gate


class Roster(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.ext = Path(tmp.name).resolve()
        self.root = self.ext / "project"
        self.root.mkdir()
        (self.root / ".git").mkdir()
        self.path = self.ext / "bytes.json"
        self.files, self.blobs = {}, {}
        for key in sorted(gate.REQUIRED):
            if key != gate.VERSION:
                self.add(key, b"shared")
        pin = sha256(b"shared").hexdigest()
        client = "".join(f"{pin}  {p}\n" for p in gate.CLIENT).encode()
        self.versions = "".join(f"{pin}  {p}\n" for p in sorted(gate.LOGIC_ROOTS)).encode()
        self.add(gate.VERSION, self.versions)
        for name, value in (("POLICIES", dict.fromkeys(gate.POLICIES, pin)),
                            ("CLIENT_PIN", sha256(client).hexdigest())):
            stub = patch.object(gate, name, value)
            stub.start()
            self.addCleanup(stub.stop)
        self.add("scripts/run", b"run\n", "100755")
        self.add("data/empty", b"")
        self.add("data/binary \u03b1", b"a\0\nb")
        self.listing = b"".join(f"{mode} blob {oid} {size:7}\t{p}\0".encode()
                                for p, (mode, oid, size) in sorted(self.files.items()))
        self.index = b"".join(f"{m} {oid} 0\t{p}\0".encode()
                              for p, (m, oid, _) in sorted(self.files.items()))
        self.identity = b"1"*40 + b"\n" + b"2"*40 + b"\n"
        self.calls = []
        for obj, attr, value in ((gate, "ROOT", self.root), (gate, "__file__", str(self.root / gate.SELF)),
                                 (gate.subprocess, "run", self.fake)):
            stub = patch.object(obj, attr, value)
            stub.start()
            self.addCleanup(stub.stop)

    def add(self, path, data, mode="100644"):
        oid = sha1(f"blob {len(data)}\0".encode() + data, usedforsecurity=False).hexdigest()
        self.blobs[oid] = data
        self.files[path] = mode, oid, len(data)
        disk = self.root / path
        disk.parent.mkdir(parents=True, exist_ok=True)
        disk.write_bytes(data)
        disk.chmod(int(mode[-3:], 8))

    def fake(self, cmd, *, cwd, env, input, capture_output, timeout):
        self.assertEqual(cwd, self.root)
        self.assertEqual(cmd[:4], ["/usr/bin/git", "--no-optional-locks", "-c", "core.fsmonitor=false"])
        self.assertNotIn("GIT_DIR", env)
        self.assertNotIn("GIT_WORK_TREE", env)
        self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "")
        self.assertEqual(env["GIT_NO_REPLACE_OBJECTS"], "1")
        self.assertTrue(capture_output and 0 < timeout <= 120)
        args = cmd[4:]
        self.calls.append(args[0])
        if args == ["rev-parse", "--show-toplevel"]:
            value = os.fsencode(self.root) + b"\n"
        elif args == ["rev-parse", "HEAD", "HEAD^{tree}"]:
            value = self.identity
        elif args == ["ls-tree", "-r", "-z", "-l", "--full-tree", "2"*40]:
            value = self.listing
        elif args == ["ls-files", "--stage", "-z"]:
            value = self.index
        elif args == ["cat-file", "--batch"]:
            value = b""
            for oid in input.decode().splitlines():
                data = self.blobs[oid]
                value += f"{oid} blob {len(data)}\n".encode() + data + b"\n"
        else:
            self.fail(args)
        return SimpleNamespace(returncode=0, stderr=b"", stdout=value)

    def test_objects_only(self):
        with patch.dict(os.environ, GIT_DIR="outside", GIT_WORK_TREE="other"), \
             patch.object(gate, "disk", side_effect=AssertionError):
            plan = gate.roster(False)
        self.assertEqual(plan["kind"], "git-objects")
        self.assertNotIn("ls-files", self.calls)
        self.assertEqual(plan["count"], len(self.files))
        self.assertEqual(plan["sourceSha256"], sha256(gate.encoded(plan["source"])).hexdigest())
        self.assertEqual(plan["source"]["files"]["data/binary \u03b1"]["sha256"],
                         sha256(b"a\0\nb").hexdigest())
        self.assertEqual(plan["source"]["files"]["scripts/run"]["mode"], "100755")
        self.assertNotIn(str(self.root), gate.encoded(plan).decode())
        self.path.write_bytes(gate.encoded(plan))
        with self.assertRaisesRegex(ValueError, "receipt differs"):
            gate.receipt("check", self.path)
        os.mkdir(self.root / ".lake")
        self.assertEqual(plan, gate.roster(False))
        with self.assertRaisesRegex(ValueError, "extra checkout"):
            gate.roster(True)

    def test_receipt(self):
        pin = gate.receipt("write", self.path)
        raw = self.path.read_bytes()
        disk = json.loads(raw)
        self.assertEqual(disk["kind"], "prebuild-disk")
        self.assertEqual(disk["source"], gate.roster(False)["source"])
        self.assertEqual(pin, sha256(raw).hexdigest())
        self.assertEqual(gate.receipt("check", self.path), pin)
        with self.assertRaises(FileExistsError):
            gate.receipt("write", self.path)
        for bad in (raw[:-1], b'{"count":1,' + raw[1:], raw.replace(b"1"*40, b"f"*40),
                    raw.replace(b"2"*40, b"e"*40), raw.replace(b"100644", b"100755"), raw+b" "):
            with self.subTest(size=len(bad)), self.assertRaises(ValueError):
                self.path.write_bytes(bad)
                gate.receipt("check", self.path)

    def test_tree_and_blobs(self):
        row, rest = self.listing.split(b"\0", 1)
        for bad in (rest, self.listing+row+b"\0", self.listing[:-1],
                    self.listing.replace(b"100644", b"120000"),
                    self.listing.replace(b"100644 blob", b"160000 commit"),
                    self.listing.replace(b"Main.lean", b"../Main.lean"),
                    self.listing.replace(b"Main.lean", b"data"),
                    self.listing.replace(b"Main.lean", b"scripts/run")):
            with self.subTest(size=len(bad)), patch.object(self, "listing", bad), self.assertRaises(ValueError):
                gate.roster(False)
        with patch.object(gate, "MAX_TOTAL", 8), self.assertRaisesRegex(ValueError, "size bound"):
            gate.roster(False)
        oid = self.files["Main.lean"][1]
        with patch.dict(self.blobs, {oid: b"edited"}), self.assertRaisesRegex(ValueError, "blob identity"):
            gate.roster(False)
        with patch.object(gate, "head", side_effect=[("1"*40, "2"*40), ("3"*40, "2"*40)]), \
             self.assertRaisesRegex(ValueError, "changed Git identity"):
            gate.roster(False)

    def test_index_modes_and_bytes(self):
        with patch.object(self, "index", self.index.replace(b" 0\t", b" 1\t")), \
             self.assertRaisesRegex(ValueError, "index differs"):
            gate.roster(True)
        gate.receipt("write", self.path)
        ordinary = self.root / "Main.lean"
        ordinary.chmod(0o654)
        with self.assertRaisesRegex(ValueError, "file mode"):
            gate.roster(True)
        ordinary.chmod(0o644)
        file = self.root / "scripts/run"
        file.chmod(0o700)
        with self.assertRaisesRegex(ValueError, "receipt differs"):
            gate.receipt("check", self.path)
        file.chmod(0o644)
        with self.assertRaisesRegex(ValueError, "file mode"):
            gate.roster(True)
        file.chmod(0o755)
        file.write_bytes(b"bad\n")
        with self.assertRaisesRegex(ValueError, "file content"):
            gate.roster(True)
        file.unlink()
        with self.assertRaisesRegex(ValueError, "missing checkout"):
            gate.roster(True)

    def test_policy_and_logic(self):
        result = gate.roster(False)
        files = result["source"]["files"]
        self.assertEqual(result["checks"]["logicEntries"], len(gate.LOGIC_ROOTS))
        for path in [*gate.POLICIES, *gate.CLIENT, *gate.LOGIC_ROOTS]:
            with self.subTest(path=path), patch.dict(files[path], sha256="0"*64), self.assertRaises(ValueError):
                gate.check_sources(files, self.versions)
        first, rest = self.versions.split(b"\n", 1)
        for bad in (self.versions[:-1], rest, rest + first + b"\n", first + b"\n" + self.versions,
                    self.versions.replace(b"Main.lean", b"elsewhere.lean")):
            with self.subTest(data=bad[:80]), self.assertRaises(ValueError):
                gate.check_sources(files, bad)

    def test_errors_and_shadow(self):
        original = gate.git

        def malformed(*args, **kwargs):
            result = original(*args, **kwargs)
            return result + b"unclaimed" if args[0] == "cat-file" else result

        with patch.object(gate, "git", side_effect=malformed), self.assertRaisesRegex(ValueError, "extra blob"):
            gate.roster(False)
        err = SimpleNamespace(returncode=1, stdout=b"", stderr=b"")
        with patch.object(gate.subprocess, "run", return_value=err), self.assertRaisesRegex(ValueError, "Git failure"):
            gate.roster(False)
        shadow = self.root / "scripts/__pycache__"
        shadow.mkdir()
        (shadow / "unlisted.pyc").write_bytes(b"unexpected")
        with self.assertRaisesRegex(ValueError, "extra checkout entry"):
            gate.roster(True)

    def test_checkout_aliases(self):
        file = self.root / "Main.lean"
        file.unlink()
        file.symlink_to(self.root / "Theseus.lean")
        with self.assertRaisesRegex(ValueError, "special file"):
            gate.roster(True)
        file.unlink()
        os.link(self.root / "Theseus.lean", file)
        with self.assertRaisesRegex(ValueError, "special file"):
            gate.roster(True)
        file.unlink()
        os.mkfifo(file)
        with self.assertRaisesRegex(ValueError, "special file"):
            gate.roster(True)
        file.unlink()
        file.write_bytes(b"shared")
        folder = self.root / "scripts"
        folder.rename(self.ext / "elsewhere")
        folder.symlink_to(self.ext / "elsewhere")
        with self.assertRaisesRegex(ValueError, "invalid directory"):
            gate.roster(True)

    def test_output_and_cli(self):
        (self.ext / "alias").symlink_to(self.root)
        for p in (self.root / "new", Path("relative"), self.ext / "alias/new"):
            with self.subTest(path=p), self.assertRaisesRegex(ValueError, "external receipt"):
                gate.receipt("write", p)
        with patch.object(Path, "cwd", return_value=self.ext), self.assertRaisesRegex(ValueError, "project root"):
            gate.main()
        for args in (["plan", "--git-dir=other"], ["plan", "HEAD"], ["check", "p", "--root=other"]):
            with patch.object(Path, "cwd", return_value=self.root), patch.object(sys, "argv", ["test", *args]), \
                 redirect_stderr(StringIO()), self.assertRaises(SystemExit):
                gate.main()
        self.assertFalse(self.calls)


if __name__ == "__main__":
    unittest.main()
