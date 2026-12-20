"""Recovery controls using tiny artifacts and the actual frozen tree seal."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import predecessor as p
from checkpoints import Journal, publish


class Recovery(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def reader(self, writing=False, *, repair=False):
        return Journal(self.root, dict(pin=1), A.Tree(), writing=writing, repair=repair)

    def save(self, j, name, inputs, status="ok"):
        t, r = j.lookup(name, inputs)
        self.assertIsNone(r)
        (t.path/"artifact").write_text(name)
        j.finish(t, status, {"result": status})
        return t

    def test_restart(self):
        j = self.reader(True)
        self.save(j, "one", 1)
        self.save(j, "two", 2, "failed")
        t, _ = j.lookup("three", 3)
        (t.path/"log").write_text("incomplete")
        with self.assertRaisesRegex(ValueError, "requires resume"):
            self.reader()
        j = self.reader(True)
        self.assertEqual(j.lookup("one", 1)[1], {"result": "ok"})
        self.save(j, "two", 2)
        self.save(j, "three", 3)
        self.assertEqual(j.history, dict(begin=5, ok=3, failed=1, interrupted=1))
        self.assertEqual(j.cache, dict(hits=1, misses=2))
        j.check_complete()
        before = A.Tree().snapshot(self.root)
        j = self.reader()
        for i, k in enumerate(("one", "two", "three")):
            self.assertEqual(j.lookup(k, i+1)[1], {"result": "ok"})
        j.check_complete()
        self.assertEqual(before, A.Tree().snapshot(self.root))

    def test_invalidation(self):
        j = self.reader(True)
        x = self.save(j, "root", 42)
        self.save(j, "depends", j.certificate("root"))
        self.save(j, "independent", 2)
        (x.path/"artifact").write_text("same statement, different definition")
        with self.assertRaisesRegex(ValueError, "stale artifact"):
            self.reader().lookup("root", 42)
        j = self.reader(True, repair=True)
        self.save(j, "root", 42)
        self.save(j, "depends", j.certificate("root"))
        j.lookup("independent", 2)
        self.assertEqual(j.cache, dict(hits=1, misses=2, artifact=1, dependency=1))
        j.check_complete()
        j = self.reader()
        j.lookup("root", 42)
        j.lookup("depends", j.certificate("root"))
        j.lookup("independent", 2)
        j.check_complete()

    def test_reject_incomplete(self):
        j = self.reader(True)
        a = self.save(j, "proof", 1)
        (a.path/"artifact").unlink()
        with self.assertRaisesRegex(ValueError, "stale artifact"):
            self.reader().lookup("proof", 1)
        with self.assertRaisesRegex(ValueError, "missing successful"):
            self.reader().lookup("other", 1)

    def test_failure_persisted(self):
        a = self.save(self.reader(True), "bad", 1, "failed")
        (a.path/"artifact").write_text("changed")
        with self.assertRaisesRegex(ValueError, "retained failure"):
            self.reader(True, repair=True)

    def test_duplicate(self):
        j = self.reader(True)
        self.save(j, "worker", 1)
        with self.assertRaisesRegex(ValueError, "repeated request"):
            j.lookup("worker", 1)
        with self.assertRaisesRegex(ValueError, "unconsumed"):
            self.reader().check_complete()
        with self.assertRaisesRegex(ValueError, "invalid job name"):
            j.lookup("../escape", 2)

    def test_foreign(self):
        j = self.reader(True)
        self.save(j, "worker", 1)
        with self.assertRaisesRegex(ValueError, "broken checkpoint chain"):
            Journal(self.root, dict(pin=2), A.Tree())
        extra = j.jobs/"unknown"
        extra.mkdir()
        with self.assertRaisesRegex(ValueError, "untracked job"):
            self.reader()

    def test_no_replace_or_partial(self):
        j = self.reader(True)
        path = j.event_path()
        self.save(j, "worker", 1)
        with self.assertRaises(FileExistsError):
            publish(path, {"wrong": True})
        self.reader().lookup("worker", 1)
        path.unlink()
        with self.assertRaisesRegex(ValueError, "receipt"):
            self.reader()

    def test_publish_failure_does_not_leave_a_gap(self):
        j = self.reader(True)
        first, _ = j.lookup("one", 1)
        next_job, _ = j.lookup("two", 2)
        (first.path/"artifact").write_text("written")
        with patch("checkpoints.publish", side_effect=OSError("full")):
            with self.assertRaisesRegex(OSError, "full"):
                j.finish(first, "ok", {})
        with self.assertRaisesRegex(ValueError, "reopen"):
            j.finish(next_job, "interrupted", {})
        j = self.reader(True)
        self.assertEqual(j.history, dict(begin=2, interrupted=2))
        for i, name in enumerate(("one", "two")):
            self.save(j, name, i+1)
        j.check_complete()


if __name__ == "__main__":
    A = p.load(sys.argv.pop(1))
    unittest.main()
