"""Read retained measurements only. Use one directory from observe.py per argument."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import observe as m


def read(folder):
    report = json.loads((folder / "report.json").read_bytes())
    jobs = json.loads((folder / "commands.json").read_bytes())
    axis = report["receipt"]["case"].split("-")[1]
    targets, other, roots = m.layout(axis, report["receipt"]["arm"])
    m.require(jobs == report["stages"] and len(jobs) == 3, "wrong stage list")
    for stage, job in zip(["terms", "imports", "kernel"], jobs, strict=True):
        path = folder / (stage + ".log")
        m.require(job["log"] == path.name and job["status"] == 0 and "limit" not in job
                  and job["log_sha256"] == m.replay.digest(path), "failed measurement")
    lines = (folder / "terms.log").read_text().splitlines()
    sample = Path(json.loads(lines[0])["path"]).parent
    objects = {n: m.object_path(sample, n) for n in targets}
    imports = (folder / "imports.log").read_text().splitlines()
    kernel = (folder / "kernel.log").read_text().splitlines()
    return report, targets, other, roots, sample, objects, lines, imports, kernel


class Review(unittest.TestCase):
    def test_samples(self):
        for folder in folders:
            with self.subTest(case=folder):
                r, targets, other, roots, sample, objects, lines, imports, kernel = read(folder)
                self.assertEqual((r["terms"], r["modules"]), m.scan(lines, roots, objects))
                self.assertEqual(r["resolved"], len(m.resolve(imports, sample, targets + other)))
                self.assertEqual((r["checked"], r["localImports"]), (targets, other))
                m.replay.replay_outputs(kernel, targets)
                self.assertFalse(r["fresh"] or r["acceptance"])
                self.assertEqual(set(roots), {"Stress." + n for n in r["receipt"]["roots"]})
                for path, pin in r["tools"].items():
                    self.assertEqual(m.replay.digest(Path(path)), pin)

    def test_mutations(self):
        for folder in folders:
            r, targets, other, roots, sample, objects, lines, imports, kernel = read(folder)
            with self.assertRaisesRegex(ValueError, "module count"):
                m.scan(lines[:-1], roots, objects)
            with self.assertRaisesRegex(ValueError, "owner"):
                m.scan(lines, {**roots, r["primary"]: "Witness"}, objects)
            i = targets.index("Proof")
            proof = json.loads(lines[i])
            term, = [d for d in proof["declarations"] if d["name"] == r["primary"]]
            term["body"]["distinct"] = term["body"]["expanded"]["nodes"] + 1
            with self.assertRaisesRegex(ValueError, "term size"):
                m.scan([*lines[:i], json.dumps(proof), *lines[i+1:]], roots, objects)
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                m.resolve(imports + imports[:1], sample, targets + other)
            without = [s for s in imports if not s.startswith("Proof\t")]
            with self.assertRaisesRegex(ValueError, "missing local"):
                m.resolve(without, sample, targets + other)
            for bad in [kernel[1:], kernel + kernel[:1], kernel + ["replaying Extra"]]:
                with self.assertRaisesRegex(ValueError, "requested modules"):
                    m.replay.replay_outputs(bad, targets)


if __name__ == "__main__":
    folders = list(map(Path, sys.argv[1:]))
    if not folders or len(set(folders)) != len(folders):
        raise SystemExit("Supply distinct observation folders")
    unittest.main(argv=[sys.argv[0]], verbosity=2)
