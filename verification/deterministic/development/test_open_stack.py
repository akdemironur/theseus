"""Check the role split and raw projection protocol without executing a worker."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import os
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import phases as p
import open_stack as stack
import replay as r
from predecessor import digest

SYSTEM = dict(roots=["/lib/lean"], tools={t: dict(path="/tools/" + t)
                                          for t in ("lean", "checker", "importer", "clang")})


class Stack(unittest.TestCase):
    def test_placement(self):
        folder = Path("/trial")
        work = folder / "objects"
        with p.register("finite-open") as case:
            plan = p.c.manifest(["finite-open"])
            self.assertTrue({stack.PROJECT, *stack.PINS, *stack.ROW_TOOLS, *stack.ROW_SOURCES} <= set(plan["files"]))
            commands = list(r.commands(folder, case, SYSTEM, False))
            workers = r.environments(folder, case, SYSTEM, False)
            self.assertEqual(len(commands), 42)
            self.assertEqual(list(workers), [tag for tag, _, _ in commands])
            flat = [n for n in case["graph"] if "." not in n]
            for tag, argv, output in commands:
                if tag.startswith("compile-"):
                    name = tag.removeprefix("compile-")
                    self.assertEqual(Path(output), work / stack.location(case, name))
                    self.assertEqual(argv[argv.index("-o") + 1], output)
                if tag == "project-OpenEntry":
                    self.assertEqual(argv, ["/tools/lean", "-j1", "--run", stack.PROJECT])
                    self.assertEqual(Path(output), folder / "translations/OpenEntry.lean")
            self.assertEqual([t for t, a, _ in commands if a[0] == "/tools/importer"],
                             ["write-StackProgram", "read-StackProgram", "write-StackHeader", "read-StackHeader"])
            link = "EntryLink OpenLink OpenModel ParametricClient OpenClient OpenEntry StackProgram StackHeader OpenProvider"
            for tag, allowed in {
                "compile-ProjectEntry": "StackProgram",
                "project-OpenEntry": "StackProgram",
                "compile-OpenEntry": "",
                "compile-OpenClient": "OpenModel ParametricClient OpenClient OpenEntry",
                "compile-OpenProvider": "OpenModel StackHeader",
                "compile-OpenWitness": "StackProgram",
                "compile-OpenLink": link,
                "compile-OpenAudit": " ".join(set(flat) - {"ProjectEntry"} - set(stack.INSPECTIONS)),
                "compile-EntryAudit": " ".join(set(flat) - set(stack.INSPECTIONS)),
                "compile-LiveCalls": "OpenModel",
                "compile-LiveInstall": "LiveCalls EntryLink OpenLink StackProgram StackHeader OpenProvider OpenModel",
                "compile-ClientRows": "OpenEntry OpenModel ParametricClient OpenClient LiveCalls",
                "compile-ProviderRows": "OpenProvider OpenModel StackHeader",
                "compile-LinkedRows": " ".join(flat),
                "replay": " ".join(flat),
            }.items():
                search = workers[tag]["LEAN_PATH"].split(os.pathsep)
                self.assertEqual(search[-2:], [str(work / "shared"), "/lib/lean"])
                self.assertNotIn(str(work), search)
                self.assertEqual(len(search), len(set(search)))
                self.assertCountEqual([n for n in flat if str((work / stack.location(case, n)).parent) in search],
                                      allowed.split())
            self.assertEqual(stack.paths("fresh"), stack.paths("replay"))
            with self.assertRaisesRegex(ValueError, "unregistered"):
                stack.paths("write-OpenEntry")
        legacy = p.c.case("finite")
        self.assertEqual(r.environments(folder, legacy, SYSTEM, False), r.env(work, SYSTEM))
        self.assertEqual(stack.location(legacy, "StackClient"), Path("StackClient.olean"))

    def test_hidden_inputs(self):
        with p.register("finite-open") as case:
            for name, dep in [("OpenClient", "OpenProvider"), ("OpenModel", "StackProgram"),
                              ("ParametricClient", "OpenWitness"), ("OpenProvider", "OpenEntry"),
                              ("OpenWitness", "OpenLink"), ("OpenAudit", "ProjectEntry"),
                              ("OpenEntry", "StackProgram"), ("ProjectEntry", "OpenModel"),
                              ("ClientRows", "OpenProvider"), ("ProviderRows", "OpenClient"),
                              ("LiveCalls", "OpenClient"), ("LiveInstall", "OpenLink"),
                              ("LinkedRows", "OpenAudit")]:
                bad = deepcopy(case)
                bad["graph"][name]["imports"].append(dep)
                with self.subTest(name=name, dep=dep), self.assertRaisesRegex(ValueError, "hidden input|imports"):
                    stack.check_plan(bad)
            bad = deepcopy(case)
            bad["order"].reverse()
            with self.assertRaisesRegex(ValueError, "must precede"):
                stack.check_plan(bad)
            bad = deepcopy(case)
            bad["native"]["OpenEntry"]["files"].pop()
            with self.assertRaisesRegex(ValueError, "projection recipe"):
                stack.check_plan(bad)

    def test_reviewed_inputs(self):
        with p.register("finite-open") as case:
            for path in [stack.SRC + "OpenModel.lean", stack.PROJECT, stack.PINS[0],
                         *stack.ROW_SOURCES, *stack.ROW_TOOLS,
                         "tests/framework/finite/stack.hpp", "Theseus/Framework/Finite.lean"]:
                def changed(file):
                    return "0" * 64 if file == p.c.ROOT / path else digest(file)
                with self.subTest(path=path), patch.object(stack, "digest", changed):
                    with self.assertRaisesRegex(ValueError, "stack input|stack inventory|stack reader"):
                        stack.check_plan(case)

    def test_installed_rows(self):
        reader = stack.row_reader()
        streams = {role: [module, "accepted"] for module, role in stack.ROW_MODULES.items()}
        summary = {"rows": 36, "answer": 20120111}
        with TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            def expected(native, entry):
                self.assertEqual(native, folder / "translations")
                self.assertEqual(entry, native / "OpenEntry.lean")
                return streams, summary

            # Use the real byte checker on synthetic streams without a Lean worker.
            with patch.object(stack, "row_reader", return_value=dict(reader, expected=expected)):
                for module, role in stack.ROW_MODULES.items():
                    tag = "compile-" + module
                    log = folder / (tag + ".log")
                    data = ("\n".join(streams[role]) + "\n").encode()
                    for change in (data[:-1], data.replace(b"\n", b"\r\n"), data * 2):
                        log.write_bytes(change)
                        with self.assertRaisesRegex(ValueError, role + " stream mismatch"):
                            stack.compile_output(tag, streams[role], folder)
                    log.write_bytes(data)
                    result = stack.compile_output(tag, streams[role], folder)
                    self.assertEqual(result, summary if module == stack.ROOT else None)
                # Recheck earlier output when joining the three streams.
                (folder / "compile-ProviderRows.log").write_bytes(b"unrelated\n")
                with self.assertRaisesRegex(ValueError, "provider stream mismatch"):
                    stack.compile_output("compile-LinkedRows", streams["linked"], folder)

    def test_projection_bytes(self):
        with TemporaryDirectory() as d:
            log, dest = Path(d, "output.log"), Path(d, "OpenEntry.lean")
            original = b"import Theseus.Declarations\n\n"
            log.write_bytes(original)
            with patch.object(stack, "pin", return_value=digest(log)):
                stack.projection(log, dest, write=True)
                stack.projection(log, dest)
                with self.assertRaises(FileExistsError):
                    stack.projection(log, dest, write=True)
                dest.write_bytes(original.rstrip() + b"\n")
                with self.assertRaisesRegex(ValueError, "entry bytes"):
                    stack.projection(log, dest)
                for changed in [b"warning\n" + original, original.replace(b"\n", b"\r\n")]:
                    dest.write_bytes(changed)
                    log.write_bytes(changed)
                    with self.assertRaisesRegex(ValueError, "emitted"):
                        stack.projection(log, dest)
                log.write_bytes(original)
                alias = Path(d, "alias")
                alias.symlink_to(log)
                with self.assertRaisesRegex(ValueError, "indirect"):
                    stack.projection(log, alias)

    def test_audits(self):
        for mod, count in (("EntryAudit", 4), ("OpenAudit", 19)):
            tag = "compile-" + mod
            reports = stack.reports(tag)
            self.assertEqual(len(set(reports)), count)
            source = (p.c.ROOT / stack.SRC / (mod + ".lean")).read_text()
            printed = [s.split()[-1] for s in source.splitlines() if s.startswith("#print axioms ")]
            self.assertEqual(len(printed), count)
            for line, name in zip(reports, printed, strict=True):
                self.assertTrue(line.split("'")[1].endswith("." + name))
            stack.compile_output(tag, reports)
            for bad in [reports[1:], reports[::-1], reports + reports[:1], reports + ["warning"]]:
                with self.assertRaisesRegex(ValueError, "stack compiler output"):
                    stack.compile_output(tag, bad)
        with self.assertRaisesRegex(ValueError, "stack compiler output"):
            stack.compile_output("compile-OpenClient", ["warning"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
