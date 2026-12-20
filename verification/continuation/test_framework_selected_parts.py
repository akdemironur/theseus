"""Synthetic selected family partitions. No real inputs, compiler or subprocess."""
import contextlib
import io
import hashlib
import json
import os
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import framework_selected_parts as s


class Fake:
    FAMILIES = tuple(s.COUNTS)

    def __init__(self):
        self.probes = []

    @staticmethod
    def checked(*args):
        return "synthetic"

    @staticmethod
    def write(file, data):
        file.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

    def setup(self, work):
        (work / "theseus").write_bytes(b"synthetic fixture")
        self.write(work / "versions.json", {"cli": s.digest(work / "theseus")})

    @staticmethod
    def frozen(family, point):
        # First local row deliberately has no :0 marker.
        return [(SimpleNamespace(family=family), point or f"synthetic:{i-1}")
                for i in range(1 if point else s.COUNTS[family])]

    @staticmethod
    def draws(family):
        return [("draw", f"0:{i}", SimpleNamespace(family=family))
                for i in range(int(os.environ["EPHYRA_TESTS"]))]

    @staticmethod
    def inputs(c, key):
        return {"case": vars(c), "point": key, "source": hashlib.sha256(key.encode()).hexdigest(),
                "spec": "s", "structure": "t"}

    def trial(self, path, c, key, base, probes):
        path.mkdir()
        (path / "case.cpp").write_text(key)
        (path / ".lake").symlink_to("/nonexistent/synthetic/.lake")
        (path / "artifact").write_text(path.name)
        self.write(path / "selection.json", dict(**self.inputs(c, key), stage="pass"))
        self.probes.append((path.name, probes))
        return True


class Check(unittest.TestCase):
    def exercise(self, root, seed=None, tests=None, point=None):
        parts = {}
        fake = Fake()
        for f in reversed(fake.FAMILIES):
            private = root / f
            private.mkdir()
            env = dict(TMPDIR=str(private), EPHYRA_REGRESSIONS_DIR=str(private / "scratch"))
            if seed is not None:
                env.update(EPHYRA_SEED=str(seed), EPHYRA_TESTS=str(tests))
            with patch.dict(os.environ, env, clear=True), contextlib.redirect_stdout(io.StringIO()) as capture:
                s.worker(fake, f, point, seed is not None)
            folder, = private.iterdir()
            self.assertEqual(str(folder), capture.getvalue().splitlines()[0])
            parts[f] = folder
        dst = root / "joined"
        args = parts, dst, seed, tests, point
        result = s.merge(*args)
        self.assertEqual(result, s.merge(*args, replay=True))
        summary = s.read(dst / "summary.json")
        self.assertEqual(summary["selection"]["family"], [])
        self.assertEqual(summary["failed"], [])
        for i, (row, name) in enumerate(zip(summary["planned"], summary["passed"], strict=True)):
            self.assertEqual(name, f"{i:03d}-{row['case']['family']}")
            self.assertEqual(dict(fake.probes)[name], i == 0 or row["point"].endswith(":0"))
        self.assertEqual(result["passed"], 8 if point else (8*tests if seed is not None else 157))
        return args

    def test_shapes(self):
        for options in ({}, dict(point=s.PILOT), dict(seed=0, tests=6)):
            with self.subTest(options=options), TemporaryDirectory() as name:
                self.exercise(Path(name), **options)

    def test_changes(self):
        with TemporaryDirectory() as name:
            args = self.exercise(Path(name), point=s.PILOT)
            parts, dst, *_ = args
            for file in ("summary.json", "versions.json", "000-queue/artifact"):
                path = dst / file
                prior = path.read_bytes()
                path.write_bytes(prior + b"!")
                with self.assertRaises(ValueError):
                    s.merge(*args, replay=True)
                path.write_bytes(prior)
            with self.assertRaises(ValueError):
                s.merge(dict(parts, queue=parts["ring"]), dst, None, None, s.PILOT, replay=True)
            path = dst / "000-queue/.lake"
            path.unlink()
            path.symlink_to("/nonexistent/other/.lake")
            with self.assertRaises(ValueError):
                s.merge(*args, replay=True)

    def test_descriptors(self):
        for direct, pilot in ((True, False), (False, False), (False, True)):
            jobs = s.descriptors(direct, pilot)
            self.assertEqual(len(jobs), 8)
            for f in s.COUNTS:
                self.assertEqual(jobs["selected-" + f][3:], [f, "--direct" if direct else "--frozen"] +
                                 (["--point", s.PILOT] if pilot else []))
        with self.assertRaises(ValueError):
            s.descriptors(True, True)


if __name__ == "__main__":
    unittest.main()
