"""Check the role split and raw projection protocol without executing a worker."""
from copy import deepcopy
from hashlib import sha256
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
            self.assertTrue({stack.PROJECT, *stack.PINS, *stack.ROW_TOOLS, *stack.ROW_SOURCES,
                             *stack.HIDDEN_SOURCES} <= set(plan["files"]))
            commands = list(r.commands(folder, case, SYSTEM, True))
            workers = r.environments(folder, case, SYSTEM, True)
            self.assertEqual(len(commands), 58)
            self.assertEqual(len(stack.HIDDEN), 14)
            self.assertEqual(commands[:-1], list(r.commands(folder, case, SYSTEM, False)))
            self.assertEqual(commands[-2][1][2:], case["order"])
            self.assertEqual(commands[-1][1][-1], "LinkedRows")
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
            original = set(flat) - set(stack.HIDDEN) - set(stack.INSPECTIONS)
            consumer = "OpenEntry StackContract HiddenTable HiddenClient"
            provider = "StackHeader StackRepresentation StackContract HiddenTable"
            installed = set((consumer + " " + provider + " EntryLink HiddenInstall StackProgram "
                             "StackConsumer StackLibrary").split())
            for tag, allowed in {
                "compile-ProjectEntry": "StackProgram",
                "project-OpenEntry": "StackProgram",
                "compile-OpenEntry": "",
                "compile-OpenClient": "OpenModel ParametricClient OpenClient OpenEntry",
                "compile-OpenProvider": "OpenModel StackHeader",
                "compile-OpenWitness": "StackProgram",
                "compile-OpenLink": link,
                "compile-OpenAudit": " ".join(original - {"ProjectEntry"}),
                "compile-EntryAudit": " ".join(original),
                "compile-EntryLink": "",
                "compile-LiveCalls": "OpenModel",
                "compile-LiveInstall": "LiveCalls EntryLink StackProgram StackHeader OpenProvider OpenModel",
                "compile-ClientRows": "OpenEntry OpenModel ParametricClient OpenClient LiveCalls",
                "compile-ProviderRows": "OpenProvider OpenModel StackHeader",
                "compile-HiddenTable": "",
                "compile-StackContract": "HiddenTable",
                "compile-HiddenClient": "HiddenTable",
                "compile-StackConsumer": consumer,
                "compile-StackIsolation": consumer + " StackConsumer",
                "compile-StackLibrary": provider,
                "compile-StackRepresentation": "StackContract HiddenTable",
                "compile-HiddenInstall": "EntryLink HiddenTable",
                "compile-HiddenLink": " ".join(installed),
                "compile-HiddenSequences": "HiddenTable",
                "compile-HiddenOutcome": " ".join(installed) + " HiddenLink OpenWitness",
                "compile-HiddenControls": " ".join(installed) + " HiddenLink OpenWitness StackIsolation HiddenOutcome",
                "compile-StackCalls": " ".join(installed) + " HiddenLink",
                "compile-HiddenAudit": " ".join(installed) + " HiddenLink OpenWitness StackIsolation HiddenOutcome "
                                       "HiddenControls HiddenSequences StackCalls",
                "compile-LinkedRows": " ".join(flat),
                **{tag: " ".join(flat) for tag in ("objects", "closure", "replay", "fresh")},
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

    def test_before_invoke(self):
        # Exercise real ordering and object placement, replacing all child
        # processes and their Lean-specific output checks with byte fixtures.
        data = b"synthetic"
        stamp = sha256(data).hexdigest()
        with p.register("finite-open") as case:
            pins = {r.support_paths(n)[0]: stamp for n in r.support(case)}
            limits = p.argparse.Namespace(fresh=True)
            for target, extra in [(None, None),
                                  ("compile-OpenClient", "model/OpenProvider.olean"),
                                  ("compile-StackConsumer", "entry/StackLibrary.olean"),
                                  ("compile-HiddenClient", "shared/StackProgram.olean"),
                                  ("compile-StackLibrary", "header/StackConsumer.olean"),
                                  ("project-OpenEntry", "program/OpenWitness.olean"),
                                  ("replay", "shared/OpenClient.olean")]:
                with self.subTest(target=target), TemporaryDirectory() as tmp:
                    folder = Path(tmp).resolve()
                    work = folder / "objects"
                    outputs = {tag: dest for tag, _, dest in r.commands(folder, case, SYSTEM, True)}
                    expected = list(outputs)
                    seen = []
                    if target:
                        expected = expected[:expected.index(target)]
                        self.assertIn(Path(extra).parent.name, stack.paths(target))

                    def invoke(log, argv, worker, *args):
                        tag = log.stem
                        seen.append(tag)
                        if outputs[tag] and not tag.startswith("read-"):
                            Path(outputs[tag]).write_bytes(data)
                        if target and tag == expected[-1]:
                            (work / extra).write_bytes(data)
                        if tag == target:
                            self.assertIn(str((work / extra).parent), worker["LEAN_PATH"].split(os.pathsep))
                            self.fail("unregistered object reached " + tag)
                        return []

                    with (patch.object(r.shutil, "copyfile", lambda src, dest: dest.write_bytes(data)),
                          patch.object(r.replay, "invoke", invoke), patch.object(r, "verify_support"),
                          patch.object(stack, "compile_output"), patch.object(stack, "projection"),
                          patch.object(stack, "pin", return_value=stamp)):
                        if target:
                            with self.assertRaisesRegex(ValueError, "unregistered artifact"):
                                r.execute(folder, case, SYSTEM, pins, limits)
                        else:
                            r.execute(folder, case, SYSTEM, pins, limits)
                    self.assertEqual(seen, expected)

    def test_hidden_inputs(self):
        with p.register("finite-open") as case:
            for name, dep in [("OpenClient", "OpenProvider"), ("OpenModel", "StackProgram"),
                              ("ParametricClient", "OpenWitness"), ("OpenProvider", "OpenEntry"),
                              ("OpenWitness", "OpenLink"), ("OpenAudit", "ProjectEntry"),
                              ("OpenEntry", "StackProgram"), ("ProjectEntry", "OpenModel"),
                              ("ClientRows", "OpenProvider"), ("ProviderRows", "OpenClient"),
                              ("LiveCalls", "OpenClient"), ("LiveInstall", "OpenLink"),
                              ("OpenAudit", "HiddenTable"), ("EntryAudit", "HiddenLink"),
                              ("StackConsumer", "StackLibrary"), ("StackConsumer", "StackProgram"),
                              ("StackContract", "StackRepresentation"), ("StackIsolation", "OpenModel"),
                              ("StackLibrary", "StackConsumer"), ("StackLibrary", "OpenProvider"),
                              ("HiddenInstall", "OpenLink"), ("HiddenInstall", "StackLibrary"),
                              ("HiddenLink", "OpenWitness"), ("HiddenAudit", "OpenAudit"),
                              ("LinkedRows", "OpenAudit")]:
                bad = deepcopy(case)
                bad["graph"][name]["imports"].append(dep)
                reason = "stack entry audit" if name == "EntryAudit" else "hidden input|imports"
                with self.subTest(name=name, dep=dep), self.assertRaisesRegex(ValueError, reason):
                    stack.check_plan(bad)
            bad = deepcopy(case)
            bad["order"].reverse()
            with self.assertRaisesRegex(ValueError, "must precede"):
                stack.check_plan(bad)
            bad = deepcopy(case)
            bad["order"].remove("StackIsolation")
            bad["order"].insert(bad["order"].index("StackHeader")+1, "StackIsolation")
            with self.assertRaisesRegex(ValueError, "StackIsolation must precede"):
                stack.check_plan(bad)
            bad = deepcopy(case)
            bad["graph"]["HiddenLink"]["path"] = "tests/framework/public-entry/StackInstall.lean"
            with self.assertRaisesRegex(ValueError, "HiddenLink input"):
                stack.check_plan(bad)
            with patch.dict(stack.PATHS, {"StackConsumer": stack.PATHS["StackConsumer"] + " header"}):
                with self.assertRaisesRegex(ValueError, "flat visibility"):
                    stack.check_plan(case)
            bad = deepcopy(case)
            bad["native"]["OpenEntry"]["files"].pop()
            with self.assertRaisesRegex(ValueError, "projection recipe"):
                stack.check_plan(bad)

    def test_reviewed_inputs(self):
        with p.register("finite-open") as case:
            for path in [stack.SRC + "OpenModel.lean", stack.PROJECT, stack.PINS[0],
                         *stack.ROW_SOURCES, *stack.ROW_TOOLS, *stack.HIDDEN_SOURCES,
                         "tests/framework/finite/stack.hpp", "Theseus/Framework/Finite.lean"]:
                def changed(file):
                    return "0" * 64 if file == p.c.ROOT / path else digest(file)
                with self.subTest(path=path), patch.object(stack, "digest", changed):
                    with self.assertRaisesRegex(ValueError, "stack input|stack inventory|stack reader"):
                        stack.check_plan(case)

    def test_installed_rows(self):
        reader = stack.row_reader()
        streams = {role: [module, "accepted"] for module, role in stack.ROW_MODULES.items()}
        calls = [
            (17, "create stack_open 0 -> 1 returns 1"), (17, "step push_zero 1 -> 2 returns 1"),
            (18, "step push_one 2 -> 5 returns 1"), (19, "step push_zero 5 -> 5 returns 0"),
            (17, "step stack_size 5 -> 5 returns 2"), (15, "step stack_pop 5 -> 2 returns 1"),
            (18, "step stack_pop 2 -> 1 returns 0"), (17, "step stack_pop 1 -> 1 returns 2"),
            (18, "release stack_close 1 -> 0 returns 0"),
        ]
        streams["client"] = [
            f"{i} tests/framework/finite/client.cpp:{i+5}:{col} Theseus.Framework.Finite.Table.{row}"
            for i, (col, row) in enumerate(calls)]
        streams["client"].insert(3, "rejected successful full push and same-type table swap with dead reference")
        streams["client"].append("BitStack.caller checked 9 public calls through Resume.finish and Finish.ret")
        streams["abstract calls"] = [line.replace("BitStack.caller", "BitStack.Abstract.caller")
                                     for line in streams["client"]]
        streams["abstract audit"] = stack.reports("compile-HiddenAudit")
        self.assertEqual(sha256(("\n".join(streams["abstract calls"])+"\n").encode()).hexdigest(),
                         "e31367c85a418b23bcd5d1b2f3dc493c2c4801f3f814edf6de6ed26fe70b2d8c")
        summary = {"rows": 36, "answer": 20120111}
        with TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            def expected(native, entry):
                self.assertEqual(native, folder / "translations")
                self.assertEqual(entry, native / "OpenEntry.lean")
                return streams, summary

            # Use the real byte checker on synthetic streams without a Lean worker.
            with patch.object(stack, "row_reader", return_value=dict(reader, expected=expected)):
                roles = {"StackCalls": "abstract calls", "HiddenAudit": "abstract audit", **stack.ROW_MODULES}
                for module, role in roles.items():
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
                # The original caller or original axiom list cannot fill the second role.
                for module, wrong in [("StackCalls", streams["client"]),
                                      ("HiddenAudit", stack.reports("compile-OpenAudit")),
                                      ("ProviderRows", ["unrelated"])]:
                    log = folder / ("compile-" + module + ".log")
                    data = log.read_bytes()
                    log.write_bytes(("\n".join(wrong)+"\n").encode())
                    with self.assertRaisesRegex(ValueError, roles[module] + " stream mismatch"):
                        stack.compile_output("compile-LinkedRows", streams["linked"], folder)
                    log.write_bytes(data)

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
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        folder = Path(tmp.name).resolve()
        for mod, count in (("EntryAudit", 4), ("OpenAudit", 19), ("HiddenAudit", 25)):
            tag = "compile-" + mod
            reports = stack.reports(tag)
            self.assertEqual(len(set(reports)), count)
            base = stack.ABSTRACT if mod == "HiddenAudit" else stack.SRC
            source = (p.c.ROOT / base / (mod + ".lean")).read_text()
            printed = [s.split()[-1] for s in source.splitlines() if s.startswith("#print axioms ")]
            self.assertEqual(len(printed), count)
            for line, name in zip(reports, printed, strict=True):
                self.assertTrue(line.split("'")[1].endswith("." + name))
            if mod == "HiddenAudit":
                data = ("\n".join(reports)+"\n").encode()
                self.assertEqual(sha256(data).hexdigest(),
                                 "0da25232560a357d413fea54434adf858afe0af167110bb498e55263e8f4769e")
                (folder / (tag + ".log")).write_bytes(data)
            stack.compile_output(tag, reports, folder)
            for bad in [reports[1:], reports[::-1], reports + reports[:1], reports + ["warning"]]:
                with self.assertRaisesRegex(ValueError, "stack compiler output"):
                    stack.compile_output(tag, bad, folder)
        with self.assertRaisesRegex(ValueError, "stack compiler output"):
            stack.compile_output("compile-OpenClient", ["warning"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
