"""Synthetic sources and placeholder bytes only. No Lean, Lake or driver launches."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_sdk as s


def put(path, payload=b"fixture"):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(payload)


class SDK(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("process")))
        top = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.src, self.root = top / "producer", top / "separate"
        self.root.mkdir()
        self.audit, self.occ = s.readers(self.root / s.SOURCE)
        self.plain, _ = s.readers(self.root / s.PLAIN)
        self.enterContext(patch.object(s.w, "ROOT", self.src))
        self.enterContext(patch.object(s.c, "ROOT", self.src))
        self.enterContext(patch.object(s.c, "expectations", return_value={}))
        for path in [*s.c.PINS, s.OBSERVER, s.CLI, "tests/framework/clients/Hidden.lean"]:
            put(self.src / path)
        for name in s.c.TOOLS:
            put(self.src / (name.replace(".", "/") + ".lean"), b"import Init\n")
        put(self.src / "Theseus/Declarations.lean", b"import Theseus.Small\n")
        put(self.src / "Theseus/Small.lean", b"import Init\n")
        for base in s.LIBS:
            put(self.src / base / "Lib.olean")
        for m in ["Declarations.olean", "Declarations.olean.private", "Small.olean", "Small.ir",
                  "Applications/Hidden.olean"]:
            put(self.src / s.LIBS[-1] / "Theseus" / m)

    def test_partition(self):
        plain = s.stage_sdk(self.root)
        source = s.stage_sdk(self.root, s.SOURCE)
        self.assertNotEqual(source, plain)
        self.assertEqual(s.check_sdk(self.root, s.SOURCE), source)
        self.assertEqual(s.check_sdk(self.root, s.PLAIN), plain)
        files = set(s.sdk_files(s.SOURCE))
        extra = files - set(s.sdk_files())
        self.assertEqual(extra, (set(s.c.PINS) - {"lean-toolchain"}) | {str(s.OBSERVER)})
        self.assertFalse(any("Hidden" in p or p.endswith(".py") for p in files))
        self.assertIn(str(s.LIBS[-1]/"Theseus/Declarations.olean.private"), files)
        self.assertTrue(os.access(self.root / s.SOURCE / s.CLI, os.X_OK))
        self.assertFalse((self.root / s.SOURCE / s.CLI).samefile(self.root / s.PLAIN / s.CLI))
        with self.assertRaises(FileExistsError):
            s.stage_sdk(self.root, s.SOURCE)
        with self.assertRaises(ValueError):
            s.stage_sdk(self.root, "../bad")

    def test_unapproved_members(self):
        s.stage_sdk(self.root, s.SOURCE)
        for path in ["tests/framework/clients/Hidden.lean", "foreign.py", "scripts/unapproved.lean",
                     s.LIBS[-1]/"Theseus/Applications/Hidden.olean"]:
            f = self.root / s.SOURCE / path
            with self.subTest(str(path)):
                absent = [p for p in f.parents if not p.exists()]
                put(f)
                with self.assertRaisesRegex(ValueError, "standalone SDK"):
                    s.check_sdk(self.root, s.SOURCE)
                f.unlink()
                for p in absent:
                    p.rmdir()
                s.check_sdk(self.root, s.SOURCE)

    def test_changed_verifier(self):
        s.stage_sdk(self.root, s.SOURCE)
        script = self.root / s.SOURCE / s.w.SOURCE
        script.chmod(0o600)
        script.write_bytes(b"other verifier")
        with self.assertRaisesRegex(ValueError, "standalone SDK"):
            s.check_sdk(self.root, s.SOURCE)

    def test_shadowed_support(self):
        put(self.src / s.LIBS[1] / "Theseus/Small.olean")
        with self.assertRaisesRegex(ValueError, "project namespace"):
            s.stage_sdk(self.root, s.SOURCE)

    def test_local_occurrences(self):
        sentinel = object()
        before = sys.path[:]
        with patch.object(s.w, "ROOT", Path(s.__file__).resolve().parents[2]), \
                patch.dict(sys.modules, {"occurrences": sentinel}):
            module = s.local_reader("occurrences")
            self.assertIs(sys.modules["occurrences"], sentinel)
        self.assertIs(module.c, s.c)
        self.assertEqual(Path(module.__file__).resolve().parent.name, "package-audit")
        self.assertEqual(sys.path, before)
        with self.assertRaisesRegex(ValueError, "unknown reader"):
            s.local_reader("../other")

    def test_local_reader(self):
        # No Python is loaded from the SDK. The verifier's CLI and search roots
        # alone are redirected, keeping package authority on the trusted side.
        sdk = self.root / s.SOURCE
        s.stage_sdk(self.root, s.SOURCE)
        prefix = self.root / "toolchain"
        (prefix / "lib/lean").mkdir(parents=True)
        self.assertIs(self.occ.c, self.audit)
        self.assertEqual(self.audit.search_roots(prefix), s.roots(sdk, prefix))
        self.assertNotIn(str(sdk), self.audit.__file__)
        unit = dict(mod="Native", decl="Local.program", headers=["live.hpp"], includes=[], client="")
        plan = dict(parts=[], translations=[unit])
        commands = list(self.audit.schedule([plan], False))
        native = [r[2] for r in commands if r[0] in ("write", "check")]
        self.assertEqual(native, [str(sdk / s.CLI)] * 2)
        plain = self.root / s.PLAIN
        s.stage_sdk(self.root, s.PLAIN)
        self.assertEqual(self.plain.search_roots(prefix), s.roots(plain, prefix))
        sibling = list(self.plain.schedule([plan], False))
        self.assertEqual([cmd for r, _, cmd, *_ in sibling if r in ("write", "check")],
                         [str(plain / s.CLI)] * 2)
        self.assertEqual([(r,n,args,dirs,obj) for r,n,_,args,dirs,obj in commands],
                         [(r,n,args,dirs,obj) for r,n,_,args,dirs,obj in sibling])
        self.assertEqual(self.audit.search_roots(prefix), s.roots(sdk, prefix))


if __name__ == "__main__":
    unittest.main()
