"""Corruption controls on copies of isolated history-audit jobs."""
from argparse import ArgumentParser
from pathlib import Path
import json
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"scripts"))
import framework_history_audit as A


def read_job(work, archive, version, key, mod):
    info = A.read(archive/"inputs.json")
    case = next(c for c in A.read(archive/"archive/sources/cases.json")["cases"] if c["id"] == key)
    units = info["attempt"]["groups"][key]
    return (work/version/key/mod, archive/key, version, case, mod, units, info["traversal"],
            A.module_files(archive/key, mod, units[mod]), None)


class Evidence(unittest.TestCase):
    def check_job(self, job, name=None, edit=None, refresh=None):
        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.Popen", side_effect=AssertionError):
            dest = Path(tmp)/job[0].name
            shutil.copytree(job[0], dest)
            if name is None:
                return A.audit(dest, *job[1:])
            path = dest/name
            before = path.read_bytes()
            after = edit(before)
            self.assertNotEqual(before, after)
            path.write_bytes(after)
            if refresh is not None:
                stages = A.read(dest/"stages.json")
                stages[refresh]["log"] = A.digest(path)
                (dest/"stages.json").write_text(json.dumps(stages))
            with self.assertRaises(ValueError):
                A.audit(dest, *job[1:])

    def test_checked(self):
        caller = self.check_job(CALLER)
        self.assertEqual(len(caller["laws"]), 6)
        self.assertEqual(sum(e["used"] for e in caller["laws"]), 4)
        history = self.check_job(HISTORY)
        self.assertEqual(len(history["edges"]), 4)
        self.assertEqual(history["suffix"], "finish")

    def test_skipped(self):
        self.check_job(CALLER, "audit.log", lambda b: b.replace(b" false", b" true"), 0)

    def test_wrong_receiver(self):
        self.check_job(CALLER, "audit.log", lambda b: b.replace(b"Lag.sample", b"Ticket.exchange"), 0)

    def test_missing_edge(self):
        self.check_job(HISTORY, "audit.log",
                       lambda b: b.replace(b"edge Transfer.arrayHistory", b"missing"), 0)

    def test_wrong_axiom(self):
        self.check_job(HISTORY, "audit.log", lambda b: b.replace(b"propext", b"sorryAx"), 0)

    def test_missing_cleanup(self):
        self.check_job(HISTORY, "Inspect.lean",
                       lambda b: b.replace(b" + Array.shape.cleanup t.state", b""))

    def test_import(self):
        self.check_job(HISTORY, "Library.olean", lambda b: b[:-1])

    def test_missing_replay(self):
        self.check_job(CALLER, "kernel.log", lambda b: b.replace(b"replaying Caller", b""), 1)

    def test_changed_command(self):
        self.check_job(CALLER, "stages.json", lambda b: b.replace(b"leanchecker", b"true"))

    def test_third_skip(self):
        laws = self.check_job(THIRD)["laws"]
        self.assertEqual(len(laws), 6)
        self.assertEqual([law["law"] for law in laws if not law["used"]], ["Transfer.Array.total"])
        self.check_job(THIRD, "audit.log", lambda b: b.replace(b" false", b" true"), 0)

    def test_prior_law(self):
        self.check_job(THIRD, "audit.log", lambda b: b.replace(b"Array.total", b"Array.current"), 0)

    def test_third_requires_completion(self):
        with patch.object(A, "third_ledger", return_value=({"previous": None}, 38)):
            with self.assertRaisesRegex(ValueError, "third initial coverage"):
                A.third_plan(args.round3, None, None)

    def test_changed_predecessor(self):
        with patch.object(A, "third_ledger", return_value=({"previous": {}}, 39)):
            with self.assertRaisesRegex(ValueError, "third initial predecessor"):
                A.third_plan(args.round3, None, None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for label in ("round1", "round2", "round3", "work"):
        parser.add_argument(label, type=Path)
    args = parser.parse_args()
    CALLER = read_job(args.work, args.round1, "v1", "PairedStream24", "Caller")
    HISTORY = read_job(args.work, args.round2, "v2", "ArrayA", "ArrayBody")
    THIRD = read_job(args.work, args.round3, "v3", "PairedStream28", "Caller")
    unittest.main(argv=sys.argv[:1])
