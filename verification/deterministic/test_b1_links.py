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
                wanted = {"Program", "StrideSource", "RecurrenceSource"}
                if root == "ScanAudit":
                    wanted.add("ScanProgram")
                self.assertEqual(set(job["native"]), wanted)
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
        self.assertEqual(len(b.LOCAL), 34)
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

    def test_linked_native(self):
        from unittest.mock import Mock
        unit = b.scan_unit()
        headers = ["tests/framework/synthesis/links/scan.cpp", "examples/library/search.hpp",
                   "examples/library/search_selection.cpp"]
        self.assertEqual(unit["definition"], "Theseus.Tests.WalkInput.program")
        self.assertEqual(unit["files"], headers)
        self.assertEqual(unit["flags"], ["--link", headers[1], "--include", "examples/library",
                                         "--instantiate", headers[2]])
        values = {f: str(i)*64 for i,f in enumerate(headers)}
        verify = b.phases.driver.replay.verify_native
        src = Mock(spec=Path)
        decl = "def Theseus.Tests.WalkInput.program : Theseus.Program :=\n"
        def check(hdr, definition=decl, inputs=values, recipe=unit):
            src.read_text.return_value = ("import Theseus.Syntax\n-- Declarations SHA256 " + "d"*64 + "\n"
                                          + "".join(f"-- {p} SHA256 {values[p]}\n" for p in hdr) + definition)
            verify(recipe, src, inputs)
        check(headers)
        check(headers, decl+"def Theseus.Tests.WalkInput.program_declarations : X := []\n",
              recipe=dict(unit,flags=[*unit["flags"],"--declarations"]))
        for bad in (headers[::-1], headers[1:], headers[:1], headers+[headers[0]]):
            with self.assertRaises(ValueError):
                check(bad)
        with self.assertRaises(ValueError):
            check(headers, inputs={**values, headers[-1]: "a"*64})
        with self.assertRaises(ValueError):
            check(headers, definition=decl.replace("WalkInput","Other"))
        with self.assertRaises(ValueError):
            check(headers, definition=decl+"def Theseus.Tests.WalkInput.program_declarations : X := []\n")
        with self.assertRaises(ValueError):
            check(headers, recipe=dict(unit,flags=[*unit["flags"],"--declarations"]))
        with self.assertRaises(ValueError):
            check(headers, recipe=dict(unit,flags=[]))

    def test_scan(self):
        graph, native = b.support()
        job = b.case("ScanAudit")
        order = job["order"]
        self.assertLess(order.index("ScanCaller"), order.index("ScanInstall"))
        self.assertLess(order.index("ScanFrame"), order.index("ScanWitness"))
        self.assertEqual(set(b.case("ScanCaller")["graph"]) & b.LOCAL, b.CLIENT)
        self.assertEqual(set(b.case("ScanWitness")["graph"]) & b.LOCAL, {"ScanProgram","ScanWitness"})
        for root in ("ScanNumeric","ScanAssisted","ScanFrame"):
            self.assertNotIn("ScanWitness",b.case(root)["graph"])
        for changed in ("ScanPublic","ScanCaller","ScanWitness"):
            old = graph[changed]["imports"]
            graph[changed]["imports"] = old+["ScanInstall"]
            with self.assertRaises(ValueError):
                b.restrict("ScanAudit",graph,native)
            graph[changed]["imports"] = old
        native[b.SCAN]["definition"] = "Erase.program"
        with self.assertRaises(ValueError):
            b.restrict("ScanAudit",graph,native)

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
