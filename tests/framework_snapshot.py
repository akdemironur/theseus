"""Run without the proof engine. Exercise the source and registry fingerprints."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from framework_snapshot import group, validate


class Inventory(unittest.TestCase):
    def test_group(self):
        with TemporaryDirectory() as root:
            files = [Path(root, name) for name in ["First.lean", "Second.lean"]]
            for f in files:
                f.write_text("import Theseus.Framework\n")
            original = group(files)
            self.assertEqual(original, group(reversed(files)))
            self.assertNotEqual(original, group(files[:1]))
            files[0].rename(Path(root, "Third.lean"))
            self.assertNotEqual(original, group(Path(root).glob("*.lean")))
            with self.assertRaises(ValueError):
                group(files)
            files[0].write_text("import Theseus.Logic\n")
            self.assertNotEqual(original, group(files))

    def test_registry(self):
        saved = dict(count=1, registrations={"cpp_operation": ["A", "B"]})
        validate(saved, dict(reversed(list(saved.items()))))
        for bad in [dict(saved, count=True), dict(saved, new=0), {"count": 1},
                    dict(saved, registrations={"cpp_operation": ["B", "B"]})]:
            with self.assertRaises(ValueError):
                validate(saved, bad)


if __name__ == "__main__":
    unittest.main()
