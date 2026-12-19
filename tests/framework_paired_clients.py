"""Data-only corruption controls. Run against completed paired evidence."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import framework_paired_clients as paired


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        cls.work = Path(temporary.name) / "trial"
        shutil.copytree(original, cls.work, symlinks=True)
        paired.readers.cache_clear()
        block = patch.object(subprocess, "Popen", side_effect=AssertionError("check must not execute"))
        block.start()
        cls.addClassCleanup(block.stop)
        if cls.verify() != paired.EXPECTED:
            raise ValueError("missing intact evidence")

    @classmethod
    def verify(cls):
        return paired.check(cls.work, paired.E.ROOT, paired.E.CLI)

    def corrupt(self, path, modify):
        file = self.work / path
        before = file.read_bytes()
        try:
            after = modify(before)
            self.assertNotEqual(after, before)
            file.write_bytes(after)
            with self.assertRaises(ValueError):
                self.verify()
        finally:
            file.write_bytes(before)

    def test_stream(self):
        def replace_replay(data):
            report = json.loads(data)
            report["replayed"][2] = report["drawn"][1]
            return json.dumps(report).encode()
        self.corrupt("draws.json", replace_replay)

    def test_source(self):
        self.corrupt("archive/sources/Replay2/quote.cpp", lambda text: text + b"\n")

    def test_assistance(self):
        self.corrupt("archive/proofs/Funded2/ArrayObserve.lean", lambda text: text + b"\n")

    def test_allocation_order(self):
        self.corrupt("observations/cases/Draw5/allocations.json",
                     lambda text: text.replace(b"release ", b"acquire ", 1))

    def test_replay_kernel(self):
        self.corrupt("Replay2/Caller/kernel.log", lambda text: text + b"unexpected\n")

    def test_control(self):
        self.corrupt("Reduced2/Wrong/proof.log", lambda text: text.replace(b"1 = 2", b"1 = 1"))

    def test_hidden_module(self):
        unexpected = self.work / "Draw1/Caller/ArrayBody.olean"
        try:
            unexpected.touch()
            with self.assertRaises(ValueError):
                self.verify()
        finally:
            unexpected.unlink()


if __name__ == "__main__":
    original = Path(sys.argv.pop(1))
    unittest.main()
