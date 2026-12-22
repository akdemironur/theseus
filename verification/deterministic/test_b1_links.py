"""Resolve the public source graphs without starting a proof process."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


def no_process(event, _):
    if event in {"subprocess.Popen", "os.system", "os.fork", "os.exec", "os.posix_spawn", "socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(no_process)
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_links as b

SYSTEM = dict(roots=["/fake/lean"], tools={n: dict(path="/fake/bin/" + n)
              for n in ("lean", "checker", "lake", "clang", "importer")})


class Links(unittest.TestCase):
    def test_public(self):
        graph, native = b.support()
        reached, inputs = set(), set()
        for root in b.GROUPS:
            with self.subTest(root=root):
                job = b.case(root)
                self.assertEqual(job, b.restrict(root, graph, native))
                reached.update(job["graph"])
                files = b.inputs(job)
                self.assertEqual(files, sorted(set(files)))
                self.assertTrue(all(Path(path).is_file() for path in files))
                inputs.update(files)
                self.assertEqual(set(job["native"]), {"Program", "StrideSource", "RecurrenceSource"})
                self.assertEqual(job["native"]["Program"]["definition"], "Erase.program")
                self.assertEqual(job["native"]["Program"]["files"], ["tests/framework/erase.cpp"])
                seen = set()
                for name in job["order"]:
                    info = job["graph"][name]
                    self.assertTrue(info["compile"])
                    self.assertNotIn(name, seen)
                    for dep in info["imports"]:
                        if dep in job["graph"] and job["graph"][dep]["compile"]:
                            self.assertIn(dep, seen)
                    seen.add(name)
                stages = list(b.phases.driver.replay.commands(Path("/output"), job, SYSTEM, False))
                self.assertEqual(stages[-1], ("replay", ["/fake/bin/checker", "-v", *job["order"]], None))
                self.assertEqual([name[8:] for name, _, _ in stages if name.startswith("compile-")],
                                 job["order"])
                for name in job["native"]:
                    writes, reads = [[argv for label, argv, _ in stages if label == tag + name]
                                     for tag in ("write-", "read-")]
                    self.assertEqual(writes, [[*reads[0], "--write"]])
                    self.assertEqual(len(reads), 1)
        self.assertEqual(reached & b.LOCAL, b.LOCAL)
        self.assertEqual(len(b.LOCAL), 21)
        self.assertTrue({"examples/library/list.cpp", "tests/framework/erase.cpp",
                         "examples/library/int_list.hpp"} <= inputs)

    def test_witness(self):
        a = b.case("TurnAudit")
        self.assertTrue(b.DYNAMIC <= set(a["graph"]))
        for root in ("TurnPhysical", "TurnAssisted", "TurnNumeric"):
            self.assertNotIn(b.WITNESS, b.case(root)["graph"])
        self.assertNotIn("ErasePhysical", b.case("ReturnedAudit")["graph"])

    def test_stale_header(self):
        job = b.case("TurnAudit")
        with patch.object(b.c, "digest", return_value="0"*64), self.assertRaisesRegex(ValueError, "stale"):
            b.inputs(job)

    def test_cycle_or_lost_import(self):
        graph, native = b.support()
        for dep in ("ReturnedCells", "Absent"):
            graph["TraceBuffer"]["imports"] = [dep]
            with self.assertRaisesRegex(ValueError, "circular support"):
                b.restrict("ReturnedAudit", graph, native)
        with self.assertRaisesRegex(ValueError, "unknown inference"):
            b.case("RemoveAudit")

    def test_wrong_consumer(self):
        graph, native = b.support()
        graph["TraceRule"]["compile"] = False
        with self.assertRaisesRegex(ValueError, "prebuilt consumer"):
            b.restrict("ReturnedAudit", graph, native)

    def test_crossed_groups(self):
        graph, native = b.support()
        graph["EraseAudit"]["imports"].append("TurnTrace")
        with patch.object(b, "support", return_value=(graph, native)), self.assertRaisesRegex(
                ValueError, "crossed link groups"):
            b.case("EraseAudit")


if __name__ == "__main__":
    unittest.main()
