"""Only synthetic retained mounts. No real suite or checkout traversal."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(Path.cwd()/"verification/deterministic")]
import b1_publicroots as suite


class Synthetic(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = root = Path(tmp.name).resolve()
        self.out = root / "out"
        scratch = self.out/"tmp"
        scratch.mkdir(parents=True)
        self.enterContext(patch.object(suite, "ROOT", root))
        self.names = (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
        (root/".lake").mkdir()
        for n in self.names[1:]:
            (root/n).write_text("synthetic")
        self.dirs = [scratch/"theseus-branch-test"/s for s in ("original","moved")]
        self.dirs += [scratch/"theseus-renew-test"/s for s in ("000","001","002")]
        clients = ("borrowed", "circular", "range-clients")
        self.dirs += [scratch/f"fixed-client-{i}"/f"theseus-{c}-test"/("000" if i < 2 else "000-reverse")
                      for i,c in enumerate(clients)]
        for path in self.dirs:
            path.mkdir(parents=True)
            for n in self.names:
                (path/n).symlink_to(root/n)
        (self.out/"regressions-0").mkdir()
        for name in ("000.log","commands.json"):
            (self.out/name).write_text("synthetic")

    def read(self, stage="ordinary"):
        return suite.inventory(self.out, stage, [dict(log="000.log")])[0]

    def test_exact(self):
        self.assertEqual(sum(type(v) is list for v in self.read().values()), 32)
        self.assertEqual(self.read(),self.read("differential"))
        with self.assertRaises(ValueError):
            self.read("synthetic-replay")

    def test_extra(self):
        (self.dirs[0]/"extra").symlink_to(self.path/".lake")
        with self.assertRaises(ValueError):
            self.read()

    def test_wrong_or_missing(self):
        link = self.dirs[-1]/"lean-toolchain"
        link.unlink()
        with self.assertRaisesRegex(ValueError,"suite mount"):
            self.read()
        link.symlink_to(self.path/"lakefile.toml")
        with self.assertRaisesRegex(ValueError,"suite mount"):
            self.read()

    def test_alias(self):
        (self.out/"tmp"/"fixed-client-x").symlink_to(self.dirs[2])
        with self.assertRaisesRegex(ValueError,"indirect"):
            self.read()


if __name__ == "__main__":
    unittest.main()
