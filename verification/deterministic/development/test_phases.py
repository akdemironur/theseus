"""Protocol tests only. No toolchain, proof, campaign or replay subprocess."""
from argparse import Namespace
from pathlib import Path
import json
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import phases as p

STRESS = """calls-1 calls-2 calls-4 calls-8 calls-16 live-1 live-2 live-4 live-8 live-16
            branches-1 branches-2 branches-4 branches-8 branches-16 prefix-1 prefix-2 prefix-4 prefix-8""".split()
EXPECTED = [
    "matrix panel overlap-controls pilot",
    "occurrence inspect moved resources spatial events write direct shared record-policy record-prices record-controls",
    "views direct-adapters mixed matching queue-endpoint view-cost view-cost-controls",
    "physical scan drain joint separate agreement manual explicit interleaved potential partial-source",
    "composition active-cut active-frame boundaries growth growth-traversal growth-combinations "
    "partial-combinations interaction-costs",
    "recurrence invariant scalar-infer mutable-vc auxiliary auxiliary-binary chain-compare physical-scan owned-progress templates "
    "remove-inference erase-helper propagation discovery scalar-discovery region-discovery scalar-discovery-cost region-discovery-cost",
    "extraction normalize normalize-budget residual-queue proof-tokens join residual shadow shadow-controls prefix-16-timeout "
    + " ".join(STRESS + [f"{s}-{a}" for s in STRESS for a in ("pair", "review")]),
    "pure dispatch checksum-linear linked-room checksum-edges",
    "seek clients count pair transport routes route-costs substitution-cost substitution-controls shifted-getter",
    "lowering exit-stores tick-binding",
    "protocol equal bookkeeping release-frame commit-ledger protocol-costs",
    """spec-ownership invoke-depth tree edits reuse choice choice-controls warm warm-review warm-records warm-controls warm-costs
       ranked ranked-check ranked-controls command-cost command-cost-check command-terms command-terms-check command-cost-controls
        current-binding bound bound-check bound-controls editor maintenance prune-controls diagnostic-test
       diagnostic-panel diagnostic-review public-spans public-spans-controls
       one-award one-erase one-queue one-unique one-combined invoke invoke-controls spec spec-check spec-controls""",
    "finite finite-outcome finite-open finite-cost finite-cost-controls finite-public open-cost open-cost-controls",
    """controls-A controls-B controls-Both package-A package-B package-Both
       occurrences-A occurrences-B occurrences-Both
       occurrences-controls-A occurrences-controls-B occurrences-controls-Both bad-supply bad-supply-check bad-supply-controls relink projected projected-check projected-controls
       projected-original projected-pair projected-pair-controls workflow-plan workflow-run workflow-check""",
]


class Selection(unittest.TestCase):
    @patch.object(p.subprocess, "run")
    def test_discovery(self, run):
        run.return_value.returncode = 8
        for job, folder in [("discovery", ""), ("scalar-discovery", "strong/"), ("region-discovery", "regions/")]:
            with self.subTest(job=job), tempfile.TemporaryDirectory() as root:
                run.reset_mock()
                self.assertEqual(p.select(5, job, False)["rows"], ["infer", "candidate"])
                out = str(Path(root).resolve() / "outputs")
                self.assertEqual(p.invoke(5, job, [out]), 8)
                self.assertEqual(run.call_args.args[0], ["bash", f"tests/framework/discovery/{folder}verify.sh", out])
                self.assertNotIn("LEAN_PATH", run.call_args.kwargs["env"])
                if folder:
                    with self.assertRaisesRegex(ValueError, "missing @build"):
                        p.invoke(5, job + "-cost", [out])
                Path(out).mkdir()
                for bad in (out, str(p.c.ROOT / "local-results")):
                    with self.assertRaisesRegex(ValueError, "new external"):
                        p.invoke(5, job, [bad])
                self.assertEqual(run.call_count, 1)
                if folder:
                    self.assertEqual(p.invoke(5, job + "-cost", [out]), 8)
                    meter = "verification/deterministic/scalar-cost/" + folder[:-1] + ".py"
                    self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B", meter, out])

    @patch.object(p.subprocess, "run")
    def test_public_stack(self, run):
        run.return_value.returncode = 9
        with tempfile.TemporaryDirectory() as root:
            start = Path(root).resolve()
            entry = start / "entry"
            args = [str(start), str(entry), str(start / "audit")]
            with self.assertRaisesRegex(ValueError, "missing @public"):
                p.invoke(12, "finite-public", args)
            entry.mkdir()
            self.assertEqual(p.invoke(12, "finite-public", args), 9)
            self.assertEqual(run.call_args.args[0], ["bash", "tests/framework/stack-entry/check.sh", *args])
            self.assertEqual(run.call_count, 1)

    def test_binary_helper(self):
        name = "auxiliary-binary"
        with p.register(name) as case:
            self.assertEqual(case["order"][-1], "AuxiliaryTreeCellsAudit")
            self.assertEqual(sorted(case["native"]), ["TreeLibrary", "TreeProgram"])
            self.assertIn("AuxiliaryTreeAudit", case["order"])
        for module, extra, failure in [
            ("Theseus.Framework.AuxiliaryMode", "Theseus.Framework.Tree", "uses application"),
            ("AuxiliaryTreeRun", "TreeLink", "arm isolation"),
            ("AuxiliaryTreeStep", "AuxiliaryTreeRun", "arm isolation"),
            ("AuxiliaryTreeRun", "AuxiliaryTreeCells", "arm isolation"),
            ("AuxiliaryTreeCheck", "AuxiliaryTreeControls", "arm isolation"),
            ("TreeBody", "AuxiliaryTree", "law leaked"),
        ]:
            with self.subTest(module=module, extra=extra):
                with p.register(name) as altered:
                    altered["graph"][module]["imports"].append(extra)
                with patch.object(p.c, "case", return_value=altered):
                    with self.assertRaisesRegex(ValueError, failure):
                        with p.register(name):
                            self.fail("contaminated binary proof")
        case["native"]["TreeProgram"]["files"].pop()
        with self.assertRaisesRegex(ValueError, "binary tree inputs"):
            p.binary_roles(case)
        case["native"]["TreeProgram"]["flags"].clear()
        with p.register(name) as next_case:
            self.assertEqual(len(next_case["native"]["TreeProgram"]["files"]), 2)
            self.assertIn("--link", next_case["native"]["TreeProgram"]["flags"])

    def test_checksum(self):
        name = "checksum-linear"
        pure = "tests.framework.pure."
        with p.register(name) as case:
            self.assertEqual(case["order"][-1], pure + "ChecksumAudit")
            self.assertEqual(list(case["native"]), ["RecurrenceSource"])
            self.assertEqual(len(case["order"]), 17)
        for arm, other in [
            ("RecurrenceCases", pure + "DispatchChecksum"),
            (pure + "DispatchChecksum", pure + "ChecksumCertificate"),
            (pure + "ChecksumCertificate", "RecurrenceCases"),
        ]:
            with p.register(name) as altered:
                altered["graph"][arm]["imports"].append(other)
            with self.assertRaisesRegex(ValueError, "checksum arm isolation"):
                p.checksum_roles(altered)
        case["native"]["RecurrenceSource"]["files"] = case["native"]["RecurrenceSource"]["files"][:1]
        with self.assertRaisesRegex(ValueError, "checksum input"):
            p.checksum_roles(case)

    def test_slots(self):
        rows = p.matrix.load()["rows"]
        self.assertEqual(len(rows), 75)
        self.assertTrue(set(p.c.PLAN) <= p.JOBS.keys())
        self.assertTrue(p.JOBS.keys().isdisjoint(p.CALLS))
        self.assertEqual(len(p.CALLS) + len(p.JOBS), 227)
        for number, expected in enumerate(EXPECTED):
            group = p.description(number)
            self.assertFalse(group["credit"])
            self.assertEqual(list(group["jobs"]), expected.split())
            touched = {r for job in group["jobs"].values() for r in job["rows"]}
            touched.update(group["related"])
            self.assertEqual(group["unassigned"], [r["id"] for r in rows
                                                    if r["phase"] == number and r["id"] not in touched])
        self.assertEqual(p.description(13)["unassigned"], ["acceptance"])
        self.assertEqual(p.description(12)["unassigned"], ["providers", "combined-transfer", "loop-transfer",
                                                         "assist", "maintenance", "decision"])
        jobs = json.loads((p.c.ROOT / "tests/framework/invoke/jobs.json").read_text())
        self.assertEqual([x["id"] for x in jobs], [n[4:] for n in p.CALLS if n.startswith("one-")])

    def test_sources_and_commands(self):
        original = p.c.CASES, p.c.NATIVE, p.c.ENGINES, p.c.SUPPORT, p.c.FLAT, p.c.TOOLS, p.c.imports
        for name, (_, _, root, required) in p.JOBS.items():
            with self.subTest(name=name), p.register(name) as case:
                order = case["order"]
                self.assertEqual(order[-1], root)
                self.assertEqual(len(set(order)), len(order))
                self.assertTrue(set(required.split()) <= set(order))
                for i, mod in enumerate(order):
                    for dependency in case["graph"][mod]["imports"]:
                        if dependency in order:
                            self.assertLess(order.index(dependency), i)
                commands = p.driver.templates({"cases": {name: case}}, True)[name]
                self.assertEqual(commands[-1]["argv"], ["{checker}", "--fresh", "-v", root])
                self.assertEqual(commands[-2]["argv"], ["{checker}", "-v", *order])
                self.assertEqual({s["stage"][6:] for s in commands if s["stage"].startswith("write-")},
                                 set(case["native"]) - {"OpenEntry"})
                if name == "count":
                    self.assertEqual(root, "CountReachAudit")
                    for child in ("CountAudit", "CountReached"):
                        self.assertIn(child, case["graph"][root]["imports"])
                    for child in ("CountSeries", "CountAtSite"):
                        self.assertIn(child, case["graph"]["CountReached"]["imports"])
                    for child in ("CountPositions", "CountCallAudit", "CountControls"):
                        self.assertLess(order.index(child), order.index("CountAudit"))
                    self.assertLess(order.index("CountCallSelection"), order.index("CountCallAudit"))
                    self.assertLess(order.index("CountResolve"), order.index("CountExpressions"))
                    self.assertLess(order.index("CountExpressions"), order.index("CountCallSelection"))
                    a = next(s["argv"] for s in commands if s["stage"] == "write-A")
                    expected = p.generate.UNITS["A"].command(Path("{attempt}/translations/A.lean"), True)
                    self.assertEqual(a[1:], expected[1:])
        current = p.c.CASES, p.c.NATIVE, p.c.ENGINES, p.c.SUPPORT, p.c.FLAT, p.c.TOOLS, p.c.imports
        self.assertTrue(all(a is b for a, b in zip(original, current, strict=True)))

    def test_scalar_inference(self):
        original = p.c.NATIVE, p.c.ENGINES, p.c.SUPPORT, p.c.FLAT, p.c.TOOLS, p.c.imports
        request = Namespace(phase=5, name="scalar-infer", mode="details", fresh=True)
        selected = p.focus(request)
        self.assertFalse(selected["credit"])
        plan = selected["result"]
        case = plan["cases"]["scalar-infer"]
        self.assertEqual(case["root"], "AuditInference")
        self.assertEqual(len(case["order"]), 32)
        self.assertEqual(case["order"][9:21], ["Theseus.Framework.ScalarSearch",
                                               "Theseus.Framework.ScalarStops",
                                               "Theseus.Framework.ScalarSuffix",
                                               "Theseus.Framework.ScalarRunLength",
                                               "Theseus.Framework.ScalarExtrema",
                                               "Theseus.Framework.ScalarSubarray",
                                               "Theseus.Framework.ScalarExcursion",
                                               "Theseus.Framework.ScalarWindow",
                                               "Theseus.Framework.ScalarWindowSearch",
                                               "Theseus.Framework.ScalarDistance",
                                               "Theseus.Framework.ScalarFor",
                                               "Theseus.Framework.ScalarInfer"])
        self.assertFalse({"Parity", "Check", "CountEqual", "LowerBound"} & case["graph"].keys())
        commands = plan["commands"]["scalar-infer"]
        stages = {s["stage"]: s["argv"] for s in commands}
        for name, source, definition in [
            ("Program", "scalar/search.cpp", "Demo.program"),
            ("Variants", "scalar-auto/variants.cpp", "Demo.Variants.program"),
            ("Distinct", "scalar-auto/distinct.cpp", "Demo.Distinct.program")]:
            wanted = ["{importer}", "import", "tests/framework/" + source,
                      "{attempt}/translations/" + name + ".lean", "--name", definition]
            self.assertEqual(stages["write-" + name], wanted + ["--write"])
            self.assertEqual(stages["read-" + name], wanted)
            self.assertEqual(case["graph"][name]["imports"], ["Theseus.Syntax"])
            self.assertIn(wanted[2], plan["files"])
        self.assertEqual(stages["replay"], ["{checker}", "-v", *case["order"]])
        self.assertEqual(stages["fresh"], ["{checker}", "--fresh", "-v", "AuditInference"])
        self.assertNotIn("tests/framework/erase.cpp", plan["files"])
        for name in ("commands.sha256", "inference.sha256"):
            self.assertIn("tests/framework/scalar-auto/" + name, plan["files"])
        self.assertEqual(p.c.NATIVE["Program"][0], "Erase.program")
        self.assertEqual(p.c.imports("Program", None), ["Theseus.Syntax"])
        current = p.c.NATIVE, p.c.ENGINES, p.c.SUPPORT, p.c.FLAT, p.c.TOOLS, p.c.imports
        self.assertTrue(all(a is b for a, b in zip(original, current, strict=True)))

    def test_scalar_dispatch(self):
        def check_request(args):
            self.assertEqual(args.case, ["scalar-infer"])
            self.assertEqual(p.c.NATIVE["Program"][0], "Demo.program")
            self.assertEqual(p.c.CASES[args.case[0]], "AuditInference")
            return args.mode

        for mode in ("run", "resume", "check"):
            args = Namespace(phase=5, name="scalar-infer", mode=mode, fresh=True, out=Path("unused"))
            with patch.object(p.driver, "drive", side_effect=check_request):
                self.assertEqual(p.focus(args)["result"], mode)
            self.assertEqual(p.c.NATIVE["Program"][0], "Erase.program")

    def test_scalar_mutations(self):
        prior = p.c.imports
        for target in ["Program", "Variants", "Distinct", "Automatic", "OtherLoops", "ThreePaths",
                       "Theseus.Framework.LoopSyntax", "Theseus.Framework.ScalarFlow",
                       "Theseus.Framework.ScalarSearch", "Theseus.Framework.ScalarSuffix",
                       "Theseus.Framework.ScalarRunLength", "Theseus.Framework.ScalarExtrema",
                       "Theseus.Framework.ScalarSubarray", "Theseus.Framework.ScalarExcursion",
                       "Theseus.Framework.ScalarWindow", "Theseus.Framework.ScalarWindowSearch",
                       "Theseus.Framework.ScalarDistance",
                       "Theseus.Framework.ScalarFor", "Theseus.Framework.ScalarStops", "AuditInference", "native", "order", "prebuilt"]:
            with self.subTest(target=target):
                with p.register("scalar-infer") as case:
                    if target == "native":
                        case["native"]["Program"]["definition"] = "Erase.program"
                    elif target == "order":
                        case["order"].reverse()
                    elif target == "prebuilt":
                        case["graph"]["Theseus.Framework.ScalarInfer"]["compile"] = False
                    else:
                        case["graph"][target]["imports"].append("LowerBound")
                with patch.object(p.c, "case", return_value=case), self.assertRaises(ValueError):
                    with p.register("scalar-infer"):
                        self.fail()
        original = Path.read_text

        def missing(path):
            text = original(path)
            return text.replace("Demo.Auto.Below", "Demo.Auto.Lower") if path.name == "AuditInference.lean" else text

        with patch.object(Path, "read_text", missing), self.assertRaisesRegex(ValueError, "scalar audit roots"):
            with p.register("scalar-infer"):
                self.fail()
        with patch.object(p.c, "digest", return_value="changed"), self.assertRaisesRegex(ValueError, "pins"):
            with p.register("scalar-infer"):
                self.fail()
        self.assertEqual(p.c.NATIVE["Program"][0], "Erase.program")
        self.assertNotIn("scalar-infer", p.c.CASES)
        self.assertIs(prior, p.c.imports)
        with p.register("scalar-infer"):
            for name in p.SCALAR_INPUTS:
                with patch.dict(p.c.NATIVE, {name: ("wrong", ["input.cpp"], ["--declarations"])}):
                    with self.assertRaisesRegex(ValueError, "unexpected syntax-only"):
                        p.c.imports(name, None)
        self.assertIs(prior, p.c.imports)

    def test_mutable_inference(self):
        self.assertEqual(p.select(5, "mutable-vc", True)["rows"], ["infer"])
        self.assertEqual(p.description(7)["related"]["pure"],
                         [dict(phase=5, job=n) for n in ("mutable-vc", "discovery", "scalar-discovery", "region-discovery")])
        for phase, internal in [(5, False), (7, True)]:
            with self.assertRaisesRegex(ValueError, "wrong phase"):
                p.select(phase, "mutable-vc", internal)
        result = p.focus(Namespace(phase=5, name="mutable-vc", mode="details", fresh=True))
        self.assertFalse(result["credit"])
        plan = result["result"]
        case = plan["cases"]["mutable-vc"]
        self.assertEqual(case["root"], "AuditMutable")
        self.assertEqual(len(case["order"]), 27)
        self.assertEqual(case["order"][13:22],
            "FlagProgram Flag TransferProgram Reverse Partition Remove Fill FrameProgram Frame".split())
        self.assertFalse({"Consumer", "Theseus.Framework.MutableBridge", "Program", "Transfer",
                          "Theseus.Framework.ScalarInfer"} & case["graph"].keys())
        stages = {s["stage"]: s["argv"] for s in plan["commands"]["mutable-vc"]}
        base = "tests/framework/mutable/"
        for label in ["Flag", "Transfer", "Frame"]:
            name = label + "Program"
            src = base + label.lower() + ".cpp"
            wanted = ["{importer}", "import", src, "{attempt}/translations/" + name + ".lean",
                      "--name", "Demo." + label + ".program"]
            self.assertEqual(stages["write-" + name], wanted + ["--write"])
            self.assertEqual(stages["read-" + name], wanted)
            self.assertEqual(case["graph"][name]["imports"], ["Theseus.Syntax"])
            self.assertIn(src, plan["files"])
            self.assertIn(base + name + ".lean", plan["files"])
        for pin in ["commands", "imports", "inference"]:
            self.assertIn(base + pin + ".sha256", plan["files"])
        self.assertEqual(stages["replay"], ["{checker}", "-v", *case["order"]])
        self.assertEqual(stages["fresh"], ["{checker}", "--fresh", "-v", "AuditMutable"])
        for mode in ("run", "resume", "check"):
            args = Namespace(phase=5, name="mutable-vc", mode=mode, fresh=False, out=Path("unused"))
            with patch.object(p.driver, "drive", return_value=None) as drive:
                p.focus(args)
                self.assertEqual(drive.call_args.args[0].case, ["mutable-vc"])
        self.assertEqual(p.c.NATIVE["Program"][0], "Erase.program")
        self.assertNotIn("mutable-vc", p.c.CASES)

    def test_mutable_drift(self):
        original = Path.read_text
        for file, old, new, error in [
                ("commands.sha256", "Fill.lean", "Consumer.lean", "commands pins"),
                ("imports.sha256", "TransferProgram.lean", "FrameProgram.lean", "imports pins"),
                ("inference.sha256", "MutableCall.lean", "MutableBridge.lean", "inference pins"),
                ("FrameProgram.lean", "Demo.Frame.program", "Demo.Flag.program", "native definition"),
                ("Flag.lean", "namespace Demo.Flag", "namespace Demo.Other", "applications"),
                ("AuditMutable.lean", "Demo.Transfer.Fill", "Demo.Transfer.Remove", "audit roots"),
                ("MutableFlow.lean", "namespace ", "-- Demo.Flag\nnamespace ", "demo in shared")]:
            def changed(path):
                text = original(path)
                return text.replace(old, new) if path.name == file else text

            with self.subTest(file=file), patch.object(Path, "read_text", changed), self.assertRaisesRegex(
                    ValueError, error), p.register("mutable-vc"):
                self.fail()
        for mod in ("FlagProgram", "Reverse", "Frame", "Theseus.Framework.LoopSyntax", "Theseus.Framework.MutableInfer",
                    "tests.framework.PackageScope", "AuditMutable"):
            with p.register("mutable-vc") as case:
                case["graph"][mod]["imports"].append("Consumer")
            with self.subTest(mod=mod), patch.object(p.c, "case", return_value=case), self.assertRaises(
                    ValueError), p.register("mutable-vc"):
                self.fail()
        with p.register("mutable-vc"):
            for mod in p.MUTABLE_INPUTS:
                definition, sources, _ = p.c.NATIVE[mod]
                with patch.dict(p.c.NATIVE, {mod: (definition, sources, ["--declarations"])}):
                    with self.assertRaisesRegex(ValueError, "unexpected syntax-only"):
                        p.c.imports(mod, None)
        self.assertEqual(p.c.NATIVE["Program"][0], "Erase.program")
        self.assertNotIn("mutable-vc", p.c.CASES)

    def test_partial_metadata_and_missing_controls(self):
        with patch.object(p.c, "digest", return_value="stale"), self.assertRaisesRegex(ValueError, "stale"):
            with p.register("joint"):
                self.fail()
        self.assertNotIn("joint", p.c.CASES)
        altered = p.c.case("tree")
        altered["order"].remove("TreeWitness")
        with patch.object(p.c, "case", return_value=altered), self.assertRaisesRegex(ValueError, "lost"):
            with p.register("tree"):
                self.fail()

    def test_matched_roots(self):
        with p.register("moved") as case:
            self.assertIn("examples/library/award.hpp", p.c.TOOLS)
            self.assertEqual(case["native"], {"Moved": dict(definition="Theseus.Tests.Diagnostics.shifted",
                files=["tests/framework/diagnostics/moved.hpp"], flags=["--library", "--declarations"])})
            self.assertLess(case["order"].index("Moved"), case["order"].index("MovedRead"))
        with patch.object(p.c, "digest", return_value="stale"), self.assertRaisesRegex(ValueError, "stale"):
            with p.register("moved"):
                self.fail()
        with p.register("chain-compare") as case:
            case["graph"]["ChainCompareManual"]["imports"].append("ChainCompareSearch")
        with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, "chain helper"):
            with p.register("chain-compare"):
                self.fail()
        with p.register("physical-scan") as scan:
            order = scan["order"]
            order.remove("tests.framework.PhysicalCalls")
            order.insert(0, "tests.framework.PhysicalCalls")
        with patch.object(p.c, "case", return_value=scan), self.assertRaisesRegex(ValueError, "reference calls"):
            with p.register("physical-scan"):
                self.fail()

    def test_ownership_roles(self):
        with p.register("direct-adapters") as direct:
            direct["graph"]["DirectUnique"]["imports"].append("Theseus.Library.Unique.Implementation")
        with patch.object(p.c, "case", return_value=direct), self.assertRaisesRegex(ValueError, "public adapter"):
            with p.register("direct-adapters"):
                self.fail()
        for name, mod, reason in [
            ("spec-ownership", "UniqueWitness", "witness exposed"),
            ("owned-progress", "tests.framework.PhysicalCalls", "before drain")
        ]:
            with p.register(name) as case:
                order = case["order"]
                order.remove(mod)
                order.insert(0, mod)
            with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, reason):
                with p.register(name):
                    self.fail()

    @patch.object(p.subprocess, "run")
    def test_warm_path(self, run):
        run.return_value.returncode = 0
        base = "verification/deterministic/warm/"
        with tempfile.TemporaryDirectory() as out:
            out = str(Path(out).resolve())
            support, dest = out + ":" + str(p.HERE), out + "/next"
            self.assertEqual(p.invoke(11, "warm", [support, dest]), 0)
            self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B", base + "trial.py", dest])
            self.assertEqual(run.call_args.kwargs["env"]["LEAN_PATH"], support)
            for name, file, args in [("warm-review", "review", [out]), ("warm-records", "test_buildlog", [out]),
                                     ("warm-costs", "test_metrics", []), ("warm-controls", "test_trial", [])]:
                self.assertEqual(p.invoke(11, name, args), 0)
                self.assertNotIn("LEAN_PATH", run.call_args.kwargs["env"])
                self.assertEqual(run.call_args.args[0][3:], [base + file + ".py", *args])
            with self.assertRaisesRegex(ValueError, "new external"):
                p.invoke(11, "warm", [support, out])

    def test_agreement(self):
        with p.register("agreement") as case:
            self.assertEqual(case["root"], "tests.framework.partial.JointAudit")
            self.assertEqual(len(set(p.AGREEMENT.split())), 20)
            self.assertIn(p.PARTIAL, p.c.TOOLS)
            self.assertEqual(case["graph"][case["root"]]["imports"], [
                "Theseus.Framework.JointAgreement", "tests.framework.AuditParts",
                "tests.framework.partial.Separate", "tests.framework.partial.Controls",
                "tests.framework.PhysicalCalls", "tests.framework.PhysicalPrefix",
                "tests.framework.PhysicalControls"])
        case["order"].remove("Theseus.Framework.JointAgreement")
        with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, "lost"):
            with p.register("agreement"):
                self.fail()
        with patch.object(p, "AGREEMENT", p.AGREEMENT.rsplit(maxsplit=1)[0]), self.assertRaisesRegex(
                ValueError, "audit scope"):
            with p.register("agreement"):
                self.fail()

    def test_loop_comparisons(self):
        for name in ("manual", "explicit"):
            with p.register(name) as case:
                self.assertIn(p.PARTIAL, p.c.TOOLS)
                self.assertEqual(case["root"], "tests.framework.partial." + name.title())
                self.assertEqual(case["graph"][case["root"]]["imports"], ["tests.framework.partial.Separate"])
            peer = "Manual" if name == "explicit" else "Explicit"
            case["graph"]["tests.framework.partial." + peer] = {}
            with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, "crossed loop"):
                with p.register(name):
                    self.fail()
            with patch.object(p.c, "digest", return_value="stale"), self.assertRaisesRegex(ValueError, "stale"):
                with p.register(name):
                    self.fail()

    def test_seek_clients(self):
        with p.register("clients") as case:
            self.assertEqual(case["root"], "SeekClientCompare")
            roles = ["SeekClientLink", "SeekClientAudit", "SeekClientCompare"]
            self.assertEqual([m for m in case["order"] if m.startswith("SeekClient")], roles)
            self.assertTrue(all(case["graph"][m]["base"] == "tests/framework/algorithms" for m in roles))
        deps = case["graph"]["SeekInstances"]["imports"]
        for source, reason in [("Theseus.Applications.SeekWitness", "link boundary"),
                               ("Theseus.Applications.Seek.Implementation", "premature client result")]:
            deps.append(source)
            with self.assertRaisesRegex(ValueError, reason):
                p.client_roles(case)
            deps.pop()

    def test_equal_returns(self):
        with p.register("equal") as case:
            self.assertEqual(case["root"], "ProtocolEqualAudit")
            self.assertLess(case["order"].index("Theseus.Framework.ProtocolReturns"),
                            case["order"].index("ProtocolEqual"))
            self.assertLess(case["order"].index("ProtocolEqual"), case["order"].index("ProtocolWitness"))
            self.assertLess(case["order"].index("ProtocolWitness"), case["order"].index("ProtocolEqualLink"))
        case["graph"]["ProtocolEqual"]["imports"].append("ProtocolWitness")
        with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, "identity imports"):
            with p.register("equal"):
                self.fail()

    def test_cleanup_roles(self):
        for name, extra, msg in [
                ("growth-combinations", "GrowthLink", "old growth result"),
                ("growth-traversal", "InteractionCleanup", "cleanup in traversal")]:
            with p.register(name) as case:
                case["graph"][extra] = {}
            with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, msg):
                with p.register(name):
                    self.fail()
        with p.register("partial-combinations"):
            self.assertIn(p.PARTIAL, p.c.TOOLS)

    def test_indirect_growth_witness(self):
        with p.register("growth-combinations") as case:
            case["graph"]["GrowthClient"]["imports"].append("Theseus.Library.Mini.Witness")
        with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, "early growth witness"):
            with p.register("growth-combinations"):
                self.fail()

    def test_active_and_linked_inputs(self):
        steps = "ActiveCut ActiveCutResume ActiveCutEnd ActiveCutControls".split()
        frame = "ActiveFrame ActiveFrameMain ActiveFrameRead ActiveFrameAudit".split()
        linked = ["tests.framework.pure.Linked" + m for m in ("Room", "Reverse", "Client", "Controls", "Audit")]
        original = p.c.PLAN.copy()
        for name, modules, sources in [
                ("active-cut", steps + ["ActiveCutAudit"], ["body_failure.cpp"]),
                ("active-frame", steps + frame, ["body_failure.cpp"]),
                ("linked-room", linked, ["int_list.hpp", "list.cpp"])]:
            with self.subTest(name=name), p.register(name) as case:
                self.assertEqual(case["native"], {})
                self.assertEqual([m for m in case["order"] if m.startswith(("Active", "tests.framework.pure."))],
                                 modules)
                self.assertEqual([s for s in p.c.TOOLS if s.startswith("examples/library/")],
                                 ["examples/library/" + s for s in sources])
                self.assertEqual(case["root"], modules[-1])
                self.assertEqual(p.c.PLAN, original)
            with patch.object(p.c, "digest", return_value="stale"), self.assertRaisesRegex(ValueError, "stale"):
                with p.register(name):
                    self.fail()
            self.assertNotIn(name, p.c.CASES)

    def test_active_and_linked_cuts(self):
        ll, local = "Theseus.Library.IntList.", "tests.framework.pure.Linked"
        for job, importer, leak, reason in [
                ("active-cut", "ActiveCutResume", "ActiveFrameMain", "ActiveCutResume inputs"),
                ("active-frame", "ActiveFrameRead", "ActiveCutAudit", "ActiveFrameRead inputs"),
                ("active-frame", "Theseus.Logic.Start", "Theseus.Library.Recovery.Witness", "witness"),
                ("active-cut", "Theseus.Framework.LifetimeComposition", "Theseus.Library.Recovery.Body",
                 "failure in generic"),
                ("linked-room", local + "Room", local + "Controls", "Room inputs"),
                ("linked-room", "Theseus.Framework.Pure", "Theseus.Framework.PureHints", "producer"),
                ("linked-room", ll + "ReverseStep", ll + "Reverse", "completed provider"),
                ("linked-room", ll + "ClientScript", "Theseus.Applications.ChainAPI", "open list client"),
                ("linked-room", "Theseus.Applications.ChainTurn", ll + "Program", "chain provider"),
                ("linked-room", "Theseus.Applications.ChainTurn", local + "Controls", "local boundary")]:
            with self.subTest(importer=importer, leak=leak):
                with p.register(job) as case:
                    case["graph"][importer]["imports"].append(leak)
                with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, reason):
                    with p.register(job):
                        self.fail()
        with p.register("active-cut") as case:
            case["graph"]["Theseus.Applications.Unused"] = {"imports": []}
        with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, "graph closure"):
            with p.register("active-cut"):
                self.fail()

    def test_audited_families(self):
        for job, root, module, hidden in (
            ("queue-endpoint", "EndpointPaths", "EndpointResult", "EndpointLinked"),
            ("checksum-edges", "ChecksumEdgeAudit", "ChecksumBridge", "tests.framework.pure.ChecksumCertificate"),
            ("residual-queue", "ResidualQueueChecks", "ResidualCalls", "Theseus.Library.Queue.Implementation"),
            ("commit-ledger", "ProtocolCommitAudit", "ProtocolLive", "ProtocolCommitLink"),
        ):
            with self.subTest(job=job), p.register(job) as case:
                self.assertEqual(case["order"][-1], root)
                graph = case["graph"]
                # Add the leak through a shared import. All local headers still match.
                parent = {"EndpointResult": "Theseus.Library.Reverse.ClientCleanup",
                          "ChecksumBridge": "TemplateChecksum",
                          "ResidualCalls": "Theseus.Library.Queue.Calls",
                          "ProtocolLive": "Theseus.Framework.ProtocolTotals"}[module]
                graph[parent]["imports"].append(hidden)
                with self.assertRaisesRegex(ValueError, "unexpected dependency of " + module):
                    p.family_roles(job, case)
                graph[parent]["imports"].pop()
                graph[root]["imports"].pop()
                with self.assertRaisesRegex(ValueError, "proof inputs"):
                    p.family_roles(job, case)
        with p.register("residual-queue") as case:
            self.assertEqual(case["graph"]["EraseInput"]["imports"], ["Theseus.Syntax"])
            case["native"]["EraseInput"]["definition"] = "Erase.program"
            with self.assertRaisesRegex(ValueError, "residual translation"):
                p.family_roles("residual-queue", case)

    @patch.object(p.subprocess, "run")
    def test_prepared_audits(self, run):
        run.return_value.returncode = 0
        for phase, name, requested in (
            (8, "shifted-getter", ["Getter", "GetterResults", "GetterAudit"]),
            (11, "current-binding", ["BindingRead", "BindingCount", "BindingReset", "BindingAudit"]),
        ):
            argv = ["leanchecker", "-v", *requested]
            job = p.select(phase, name, False)
            self.assertEqual((job["inputs"], job["argv"]), (["@paths"], argv))
            for result in (requested[::-1], requested[:-1], requested + requested[-1:], requested[:-1] + ["Other"]):
                run.return_value.stdout = "".join("replaying " + n + "\n" for n in result)
                with patch.object(p.sys.stdout, "write"):
                    if result == requested[::-1]:
                        self.assertEqual(p.invoke(phase, name, [str(p.HERE)]), 0)
                    else:
                        with self.assertRaisesRegex(ValueError, "requested modules"):
                            p.invoke(phase, name, [str(p.HERE)])
                self.assertEqual(run.call_args.args[0], argv)
                self.assertEqual(run.call_args.kwargs["env"]["LEAN_PATH"], str(p.HERE))

    @patch.object(p.subprocess, "run")
    def test_current_commands(self, run):
        root = str(p.HERE)
        obs = str(p.HERE / "test_phases.py")
        run.return_value.returncode = 8
        with tempfile.TemporaryDirectory() as folder:
            out = str(Path(folder).resolve() / "output")
            for name, module, mode, args, tail in (
                ("bound", "bound", ["run"], [root, root, out], []),
                ("bound-check", "bound", ["check"], [root, root, root], ["--against", obs]),
                ("bound-controls", "test_bound", [], [root, root, root], []),
            ):
                self.assertEqual(p.invoke(11, name, [*args, *tail[1:]]), 8)
                self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B",
                    p.D + "warm/" + module + ".py", *mode, *args, *tail])
        with self.assertRaisesRegex(ValueError, "observation"):
            p.invoke(11, "bound-check", [root] * 4)

    def test_ordered_lowering(self):
        selection = p.select(9, "lowering", False)
        self.assertEqual(selection["argv"][-3:], ["@new", "--check", "--orders"])
        project = p.c.ROOT / "tests/framework/lowering/project.py"
        modules = runpy.run_path(str(project))["modules"]
        base, extended = modules(), modules(True)
        self.assertEqual((len(base), len(extended), len(set(extended))), (16, 43, 43))
        self.assertEqual(base, extended[:len(base)])
        family = "tests.framework.lowering."
        self.assertEqual(extended[-9:], [family + m for m in
            ("ReflectAudit", "BranchProfile", "JoinChecks", "FindSymbolic", "SumSymbolic",
             "SymbolicComplete", "SymbolicControls", "SymbolicResults", "SymbolicAudit")])
        seen = set()
        for name in extended:
            if name.startswith(family):
                source = p.c.ROOT / Path(*name.split(".")).with_suffix(".lean")
                for line in source.read_text().splitlines():
                    if line.startswith("import " + family):
                        self.assertIn(line.split()[1], seen)
            seen.add(name)
        self.assertIn(family + "EntryAudit", seen)
        self.assertIn(family + "ExitSitesAudit", seen)
        self.assertIn(family + "AllOrders", seen)
        self.assertIn(family + "ReflectNegative", seen)

    @patch.object(p.subprocess, "run")
    def test_tick_binding(self, run):
        modules = ["tests.framework.lowering.TickBinding", "tests.framework.lowering.TickBindingAudit"]
        argv = ["leanchecker", "-v", *modules]
        self.assertEqual(p.select(9, "tick-binding", False),
                         dict(rows=["binding"], argv=argv, inputs=["@paths"]))
        paths = [str(p.HERE), str(p.c.ROOT)]
        ordered = p.os.pathsep.join(paths)
        with self.assertRaises(ValueError):
            p.invoke(9, "tick-binding", paths)
        run.assert_not_called()
        run.return_value.returncode = 0
        for emitted in (modules[::-1], modules[:1], modules + ["tests.framework.lowering.ExitSites"]):
            run.return_value.stdout = "".join("replaying " + m + "\n" for m in emitted)
            with patch.object(p.sys.stdout, "write"):
                if len(emitted) == 2:
                    self.assertEqual(p.invoke(9, "tick-binding", [ordered]), 0)
                else:
                    with self.assertRaisesRegex(ValueError, "requested modules"):
                        p.invoke(9, "tick-binding", [ordered])
            self.assertEqual(run.call_args.args[0], argv)
            self.assertEqual(run.call_args.kwargs["env"]["LEAN_PATH"], ordered)

    def test_projection_roles(self):
        with p.register("bookkeeping") as case:
            self.assertEqual(case["root"], "ProtocolCompressedAudit")
            self.assertLess(case["order"].index("ProtocolCompressed"), case["order"].index("ProtocolWitness"))
        early = case["graph"]["Theseus.Framework.ProtocolSchedule"]["imports"]
        early.append("ProtocolLink")
        with self.assertRaisesRegex(ValueError, "implementation in public"):
            p.bookkeeping_roles(case)
        early.pop()
        case["graph"]["ProtocolPrefixCompare"]["imports"].append("ProtocolWitness")
        with self.assertRaisesRegex(ValueError, "public trace imports"):
            p.bookkeeping_roles(case)
        self.assertEqual(p.description(8)["jobs"]["routes"]["inputs"], ["@build", "@new"])

    def test_registered_extensions(self):
        panel = p.c.inventory()
        registered = set()
        for job in ("direct-adapters", "matching", "chain-compare", "templates", "remove-inference",
                    "erase-helper", "physical-scan", "owned-progress", "auxiliary-binary"):
            with p.register(job) as case:
                registered.update(case["order"])
        extensions = {m for group in p.c.PHASE_ONLY.values() for m in group.split()}
        self.assertFalse(extensions - registered)
        self.assertTrue(extensions.isdisjoint(m for c in panel.values() for m in c["order"]))

    def test_interleaved_and_stack_cuts(self):
        for job, module, leak, why in (
                ("interleaved", "OpenClear", "Destructor", "open clear imports provider"),
                ("interleaved", "DualClear", "Theseus.Applications.ChainCallerWitness", "premature"),
                ("interleaved", "JointResults", "InterleavedAudit", "witness boundary"),
                ("finite-outcome", "StackClient", "StackProvider", "unexpectedly imports"),
                ("finite-outcome", "StackOutcome", "StackControls", "old stack result")):
            with self.subTest(module=module):
                with p.register(job) as case:
                    case["graph"][module]["imports"].append(leak)
                with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, why):
                    with p.register(job):
                        self.fail()
        with patch.object(p.c, "digest", return_value="stale"), self.assertRaisesRegex(ValueError, "stale"):
            with p.register("interleaved"):
                self.fail()

    @patch.object(p.subprocess, "run")
    def test_incompatible_supply(self, run):
        run.return_value.returncode = 9
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            paths = [root / x for x in ("tool", "edited", "out")]
            tool, edited, out = map(str, paths)
            for d in paths[:2]:
                d.mkdir()
            self.assertEqual(p.invoke(13, "bad-supply", [tool, edited, out]), 9)
            self.assertEqual(run.call_args.args[0], ["bash", p.D + "edit-package/bad.sh", tool, edited, out])
            with self.assertRaises(ValueError):
                p.invoke(13, "bad-supply-check", [edited, out])
            paths[-1].mkdir()
            rejected = paths[-1] / "rejected"
            rejected.mkdir()
            with self.assertRaises(ValueError):
                p.invoke(13, "bad-supply", [tool, edited, out])
            for label, script in (("check", ""), ("controls", "test_")):
                self.assertEqual(p.invoke(13, "bad-supply-" + label, [edited, str(rejected)]), 9)
                self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B",
                    p.D + "package-audit/" + script + "bad_supply.py", edited, str(rejected)])
            self.assertEqual(run.call_count, 3)

    @patch.object(p.subprocess, "run")
    def test_command_cost(self, run):
        run.return_value.returncode = 8
        with tempfile.TemporaryDirectory() as tmp:
            ranked = str(Path(tmp).resolve())
            work, logs = [str(Path(ranked) / n) for n in ("edited", "terms")]
            for job, script, paths, extra in [
                ("command-cost", "whole", [ranked, work], []),
                ("command-cost-check", "check_whole", [ranked, work], []),
                ("command-terms", "compare_whole", [ranked, work, logs], ["run"]),
                ("command-terms-check", "compare_whole", [ranked, work, logs], ["check"]),
                ("command-cost-controls", "test_whole", [ranked, work, logs], []),
            ]:
                if job.endswith("-check"):
                    with self.assertRaisesRegex(ValueError, "missing"):
                        p.invoke(11, job, paths)
                    Path(paths[-1]).mkdir()
                self.assertEqual(p.invoke(11, job, paths), 8)
                self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B", p.D + "warm/" + script + ".py",
                                                       *extra, *paths])
            self.assertEqual(run.call_count, 5)

    @patch.object(p.subprocess, "run")
    def test_rank_and_release(self, run):
        run.return_value.returncode = 0
        with tempfile.TemporaryDirectory() as tmp:
            work = str(Path(tmp).resolve())
            dest = str(Path(work) / "rank")
            self.assertEqual(p.invoke(11, "ranked", [work, work, work, dest]), 0)
            self.assertEqual(run.call_args.args[0][-5:], [p.D + "warm/ranked.py", work, work, work, dest])
            for name in ["ranked-check", "ranked-controls"]:
                with self.assertRaises(ValueError):
                    p.invoke(11, name, [dest])
            run.return_value.stdout = "replaying tests.framework.lowering.ExitSites\n"
            with self.assertRaises(ValueError):
                p.invoke(9, "exit-stores", [work])
            run.return_value.stdout += "replaying tests.framework.lowering.ExitSitesAudit\n"
            self.assertEqual(p.invoke(9, "exit-stores", [work]), 0)
        with p.register("release-frame") as case:
            case["graph"]["ProtocolFrame"]["imports"].append("ProtocolWitness")
        with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, "first release"):
            with p.register("release-frame"):
                self.fail()

    def test_realization_dependencies(self):
        with p.register("release-frame") as case:
            self.assertEqual(case["root"], "ProtocolRealizeAudit")
            self.assertLess(case["order"].index("ProtocolEnumeration"), case["order"].index("ProtocolLink"))
        for src, extra, reason in [
                ("ProtocolQuota", "ProtocolLink", "concrete example"),
                ("ProtocolCases", "ProtocolWitness", "prior scheduler witness"),
                ("ProtocolDelivery", "ProtocolExamples", "delivery assumptions")]:
            with p.register("release-frame") as case:
                case["graph"][src]["imports"].append(extra)
            with patch.object(p.c, "case", return_value=case), self.assertRaisesRegex(ValueError, reason):
                with p.register("release-frame"):
                    self.fail()

    def test_no_scope_expansion(self):
        with patch.object(p.driver, "drive", return_value={"synthetic": True}) as mocked:
            args = Namespace(phase=3, name="joint", mode="check", out=Path("dummy"), fresh=True)
            self.assertFalse(p.focus(args)["credit"])
            call = mocked.call_args.args[0]
            self.assertEqual((call.mode, call.case, call.suite, call.fresh), ("check", ["joint"], None, True))
            for phase, name in [(11, "finite"), (12, "providers"), (1, "direct"), (14, "unknown")]:
                with self.assertRaises(ValueError):
                    p.select(phase, name, True)
            mocked.assert_called_once()

    @patch.object(p.subprocess, "run")
    def test_standalone_invocation(self, run):
        run.return_value.returncode = 23
        run.return_value.stdout = ""
        here = str(p.c.ROOT)
        markers = here + ":" + str(p.HERE)
        self.assertEqual(p.invoke(11, "choice", [here, markers]), 23)
        self.assertEqual(run.call_args.args[0][-3:], [here, "--lean-path", markers])
        p.invoke(6, "join", [markers])
        self.assertEqual(run.call_args.kwargs["env"]["LEAN_PATH"], markers)
        self.assertEqual(run.call_args.kwargs["env"]["LEAN_NUM_THREADS"], "1")
        count = run.call_count
        for phase, name, args in [(11, "choice", [here]), (13, "package-A", ["--bad", here]),
                                  (11, "one-award", [here]), (6, "join", [markers + ":"]),
                                  (13, "relink", [here] * 5), (8, "count", [])]:
            with self.assertRaises(ValueError):
                p.invoke(phase, name, args)
        self.assertEqual(run.call_count, count)

    @patch.object(p.subprocess, "run")
    def test_diagnostic_routes(self, run):
        run.return_value.returncode = 19
        jobs = p.description(11)["jobs"]
        cmd = ["bash", "tests/framework/diagnostics/panel.sh"]
        for name in ("diagnostic-panel", "diagnostic-review"):
            self.assertNotIn(name, p.PREPARED)
            self.assertEqual(jobs[name]["rows"], ["public", "diagnostic-test"])
        self.assertEqual(jobs["diagnostic-panel"]["inputs"], ["@invoke", "@paths", "@new"])
        self.assertEqual(jobs["diagnostic-review"]["inputs"], ["@panel"])
        with tempfile.TemporaryDirectory() as root, patch.dict(p.os.environ, LEAN_PATH="ambient"):
            root = str(Path(root).resolve())
            support = root + ":" + str(p.HERE)
            new = str(Path(root) / "new panel")
            args = [root, support, new]
            self.assertEqual(p.invoke(11, "diagnostic-panel", args), 19)
            self.assertEqual(run.call_args.args[0], cmd + args)
            self.assertNotIn("LEAN_PATH", run.call_args.kwargs["env"])
            self.assertEqual(p.invoke(11, "diagnostic-review", [root]), 19)
            self.assertEqual(run.call_args.args[0], cmd + ["--check", root])
            for bad in ([root, new], [root, support + ":", new], [root, support, root]):
                with self.assertRaises(ValueError):
                    p.invoke(11, "diagnostic-panel", bad)
            with self.assertRaises(ValueError):
                p.invoke(11, "diagnostic-review", [new])
        self.assertEqual(run.call_count, 2)

    @patch.object(p.subprocess, "run")
    def test_price_routes(self, run):
        run.return_value.returncode = 0
        for name, reader in [("public-spans", "spans.py"), ("public-spans-controls", "test_spans.py")]:
            job = p.select(11, name, False)
            self.assertEqual((job["rows"], job["inputs"]), (["public"], []))
            self.assertEqual(p.invoke(11, name, []), 0)
            self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B", "-W", "error",
                "verification/deterministic/applications/costs/" + reader])
            with self.assertRaisesRegex(ValueError, "argument count"):
                p.invoke(11, name, [str(p.HERE)])
        self.assertEqual(run.call_count, 2)

    @patch.object(p.subprocess, "run")
    def test_projected_consumer(self, run):
        run.return_value.returncode = 6
        jobs = p.description(13)["jobs"]
        self.assertEqual(jobs["projected"]["inputs"], ["@tool", "@edited", "@new"])
        self.assertEqual(jobs["projected-check"]["inputs"], ["@original", "@prior", "@edited", "@projection"])
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            folders = [base / n for n in ("tool", "old", "output", "edit", "projection")]
            for f in folders[:-1]:
                f.mkdir()
            tools, old, prior, edit, out = map(str, folders)
            with patch.dict(p.os.environ, {"LEAN_PATH": "/ambient", "THESEUS_PROJECT": old}):
                self.assertEqual(p.invoke(13, "projected", [tools, edit, out]), 6)
            self.assertEqual(run.call_args.args[0], ["bash", p.D + "edit-package/project.sh", tools, edit, out])
            self.assertNotIn("LEAN_PATH", run.call_args.kwargs["env"])
            self.assertNotIn("THESEUS_PROJECT", run.call_args.kwargs["env"])
            self.assertEqual(run.call_args.kwargs["env"]["LEAN_NUM_THREADS"], "1")
            with self.assertRaises(ValueError):
                p.invoke(13, "projected-check", [old, prior, edit, out])
            folders[-1].mkdir()
            with self.assertRaises(ValueError):
                p.invoke(13, "projected", [tools, edit, out])
            self.assertEqual(p.invoke(13, "projected-check", [old, prior, edit, out]), 6)
            self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B",
                p.D + "package-audit/projected.py", old, prior, edit, out])
            self.assertEqual(p.invoke(13, "projected-controls", [old, prior, edit, out]), 6)
            self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B",
                p.D + "package-audit/test_projected.py", old, prior, edit, out])
            self.assertEqual(run.call_count, 3)

    @patch.object(p.subprocess, "run")
    def test_ordered_workflow(self, run):
        run.return_value.returncode = 9
        with tempfile.TemporaryDirectory() as tmp:
            out = str(Path(tmp).resolve() / "trial")
            for mode in ("plan", "run", "check"):
                if mode == "check":
                    with self.assertRaisesRegex(ValueError, "missing @trial"):
                        p.invoke(13, "workflow-check", [out])
                    Path(out).mkdir()
                self.assertEqual(p.invoke(13, "workflow-" + mode, [out]), 9)
                self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B",
                    p.D + "development/workflow.py", mode, out])
            for mode in ("plan", "run"):
                with self.assertRaisesRegex(ValueError, "new external"):
                    p.invoke(13, "workflow-" + mode, [out])
            self.assertEqual(run.call_count, 3)

    @patch.object(p.subprocess, "run")
    def test_projection_pair(self, run):
        run.return_value.returncode = 9
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            folders = [root / n for n in ("tool", "old", "build", "edited", "projection", "initial")]
            for f in folders[:-1]:
                f.mkdir()
            tool, old, prior, edit, out, initial = map(str, folders)
            self.assertEqual(p.invoke(13, "projected-original", [tool, old, prior, initial]), 9)
            self.assertEqual(run.call_args.args[0],
                ["bash", p.D + "edit-package/project.sh", tool, old, prior, initial])
            with self.assertRaisesRegex(ValueError, "missing @initial"):
                p.invoke(13, "projected-pair", [old, prior, edit, out, initial])
            folders[-1].mkdir()
            for job, prefix in [("projected-pair", ""), ("projected-pair-controls", "test_")]:
                self.assertEqual(p.invoke(13, job, [old, prior, edit, out, initial]), 9)
                self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B",
                    p.D + "package-audit/" + prefix + "projected.py", old, prior, edit, out,
                    "--initial", initial])
            self.assertEqual(run.call_count, 3)

    @patch.object(p.subprocess, "run")
    def test_package_observations(self, run):
        run.return_value.returncode = 7
        jobs = p.description(13)["jobs"]
        with tempfile.TemporaryDirectory() as build:
            build = str(Path(build).resolve())
            report = Path(build) / "observation"
            report.write_text("{}")
            alias = report.with_suffix(".alias")
            alias.symlink_to(report)
            for prefix, reader in [("occurrences-", "occurrences.py"),
                                   ("occurrences-controls-", "test_occurrences.py")]:
                for target in ("A", "B", "Both"):
                    name = prefix + target
                    self.assertEqual(jobs[name]["inputs"], ["@build", "@observation"])
                    self.assertEqual(jobs[name]["rows"], ["packages"])
                    self.assertEqual(p.invoke(13, name, [build, str(report)]), 7)
                    self.assertEqual(run.call_args.args[0], ["python3", "-I", "-B",
                        "verification/deterministic/package-audit/" + reader, target, build, str(report)])
                    for bad in ([build], [build, build], [str(report), build], [build, str(alias)],
                                [build, str(report) + ".missing"]):
                        with self.assertRaises(ValueError):
                            p.invoke(13, name, bad)
        self.assertEqual(run.call_count, 6)

    @patch.object(p.subprocess, "run")
    def test_stress_receipts(self, run):
        run.return_value.returncode = 0
        with tempfile.TemporaryDirectory() as out:
            out = str(Path(out).resolve())
            book = Path(out) / "catalog.json"
            book.write_text("{}")
            for name in STRESS:
                self.assertEqual(p.invoke(6, name, [str(book), out, out]), 0)
                axis, size = name.split("-")
                arm = "eager" if name == "prefix-1" else "lazy"
                self.assertEqual(run.call_args.args[0][-7:],
                                 [str(book), out, axis, size, arm, "--support", out])
                for action, script, dest in [("pair", "pair.py", out + "/new"), ("review", "test_pair.py", out)]:
                    args = [str(book), out, out, str(book), dest]
                    self.assertEqual(p.invoke(6, name + "-" + action, args), 0)
                    self.assertEqual(run.call_args.args[0][3:], ["verification/deterministic/stress/" + script,
                        str(book), out, axis, size, arm, "--support", out, "--observation", str(book),
                        "--record", dest])
            with self.assertRaisesRegex(ValueError, "catalog file"):
                p.invoke(6, "calls-2", [out, out, out])
            with self.assertRaisesRegex(ValueError, "observation file"):
                p.invoke(6, "calls-2-pair", [str(book), out, out, out, out + "/new"])
            with self.assertRaisesRegex(ValueError, "new external"):
                p.invoke(6, "calls-2-pair", [str(book), out, out, str(book), out])
            self.assertEqual(p.invoke(6, "prefix-16-timeout", [str(book), out, out]), 0)
            self.assertEqual(run.call_args.args[0][3:], ["verification/deterministic/stress/test_timeout.py",
                             str(book), out, "prefix", "16", "lazy", "--support", out])
        self.assertEqual(run.call_count, 58)

    @patch.object(p.subprocess, "run")
    def test_prepared_replay_acknowledgements(self, run):
        names = ["Theseus.Framework.Dependencies", "Shared", "SharedLoops", "SharedAudit"]
        run.return_value.returncode = 0
        for emitted in [names, names[:-1], names + names[:1], ["Direct", *names]]:
            run.return_value.stdout = "".join("replaying " + m + "\n" for m in emitted)
            with patch.object(p.sys.stdout, "write"):
                if emitted == names:
                    self.assertEqual(p.invoke(1, "shared", [str(p.HERE)]), 0)
                else:
                    with self.assertRaisesRegex(ValueError, "requested modules"):
                        p.invoke(1, "shared", [str(p.HERE)])

    @patch.object(p.subprocess, "run")
    def test_policy_roles(self, run):
        names = ["PolicyInput", "PolicyDirect", "SharedPolicy", "PolicyAnswers", "SharedPolicyAudit"]
        self.assertEqual(p.select(1, "record-policy", False)["rows"], ["record-reuse", "record-change"])
        run.return_value.returncode = 0
        for emitted in (names, names[:3] + names[4:], names + ["Direct"]):
            run.return_value.stdout = "".join("replaying " + n + "\n" for n in emitted)
            with patch.object(p.sys.stdout, "write"):
                if emitted == names:
                    self.assertEqual(p.invoke(1, "record-policy", [str(p.HERE)]), 0)
                    self.assertEqual(run.call_args.args[0], ["lake", "env", "leanchecker", "-v", *names])
                else:
                    with self.assertRaisesRegex(ValueError, "requested modules"):
                        p.invoke(1, "record-policy", [str(p.HERE)])

    @patch.object(p.subprocess, "run")
    def test_residual_modules(self, run):
        names = ("Theseus.Framework.Residual Theseus.Framework.ResidualMode ResidualPrograms "
                 "ResidualOperations ResidualControls ResidualAudit Theseus.Framework.ResidualLink "
                 "ResidualQueue ResidualQueueAudit ResidualCosts ResidualCostAudit ResidualEraseCaller "
                 "ResidualErase ResidualEraseRun ResidualEraseChecks ResidualEraseAudit").split()
        run.return_value.returncode = 0
        for emitted in (names[::-1], names[:-1], names + names[-1:], names[:-2] + ["Other", names[-1]]):
            run.return_value.stdout = "".join("replaying " + n + "\n" for n in emitted)
            with patch.object(p.sys.stdout, "write"):
                if emitted == names[::-1]:
                    self.assertEqual(p.invoke(6, "residual", [str(p.HERE)]), 0)
                    self.assertEqual(run.call_args.args[0], ["leanchecker", "-v", *names])
                else:
                    with self.assertRaisesRegex(ValueError, "requested modules"):
                        p.invoke(6, "residual", [str(p.HERE)])


class Diagnostics(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.job = p.select(11, "diagnostic-test", False)
        cls.rows = [dict(schema="theseus.invoke-diagnostic/1", site="examples/library/unique_b.cpp:12:15",
                         proof="probe", obligation="open" if n else "closed", cause=cause, residuals=n,
                         refutation=False, first=dict(target="example") if n else None, extraneous=0)
                    for cause, n in [("missing-bound", 1), ("no-applicable-rule", 1), ("none", 0)]]
        cls.rows.append(dict(schema=1, remaining=1, obligations=[dict(id="root", goal="bound")]))

    @staticmethod
    def lines(rows):
        return "".join(json.dumps(r) + "\n" for r in rows)

    def test_report_controls(self):
        p.diagnostic_rows(self.lines(self.rows))
        for field, value in [("site", "elsewhere"), ("cause", "no-applicable-rule"),
                             ("refutation", True), ("extraneous", 1), ("residuals", 0)]:
            altered = [dict(self.rows[0], **{field: value}), *self.rows[1:]]
            with self.subTest(field=field), self.assertRaises(ValueError):
                p.diagnostic_rows(self.lines(altered))
        for altered in [self.rows[:-1], self.rows + self.rows, self.rows[::-1],
                        [*self.rows[:3], dict(self.rows[3], remaining=0)]]:
            with self.assertRaises(ValueError):
                p.diagnostic_rows(self.lines(altered))

    @patch.object(p.subprocess, "run")
    def test_required_inputs(self, run):
        digest = p.c.digest
        def missing(path):
            if path.suffix == ".olean":
                if path.name == "InvokeDiagnose.olean":
                    raise ValueError("missing installed engine")
                return "fixture"
            return digest(path)
        with patch.object(p.c, "digest", missing), self.assertRaisesRegex(ValueError, "missing installed"):
            p.diagnose(self.job, None, {})
        run.assert_not_called()
        for name in [p.PROBE, p.VERDICTS, "Theseus/Library/Unique/ProgramB.lean",
                     "Theseus/Framework/InvokeDiagnose.lean", "examples/library/unique_b.cpp",
                     "examples/library/unique_int.hpp"]:
            self.assertIn(name, self.job["sources"])

    @patch.object(p.subprocess, "run")
    def test_sequence(self, run):
        probe = p.subprocess.CompletedProcess([], 0, self.lines(self.rows).encode(), b"")
        checked = p.subprocess.CompletedProcess([], 0, (p.CONFIRM + "\n").encode(), b"")
        error = p.subprocess.CompletedProcess([], 12, b"", b"failure")
        stderr = p.subprocess.CompletedProcess([], 0, b"", b"warning")
        wrong = p.subprocess.CompletedProcess([], 0, b"three controls\n", b"")
        timeout = p.subprocess.TimeoutExpired([], 240)
        with tempfile.TemporaryDirectory() as work, patch.object(p, "diagnostic_inputs",
                return_value=self.job["sources"]), patch.object(p.sys.stdout, "write"):
            for i, (stages, expected) in enumerate([([probe, checked], 0), ([error], 12),
                    ([probe, error], 12), ([timeout], 124), ([stderr], None),
                    ([probe, stderr], None), ([probe, wrong], None)]):
                folder = Path(work).resolve() / str(i)
                run.reset_mock()
                run.side_effect = stages
                if expected is None:
                    with self.assertRaises(ValueError):
                        p.invoke(11, "diagnostic-test", [str(folder)])
                else:
                    self.assertEqual(p.invoke(11, "diagnostic-test", [str(folder)]), expected)
                self.assertEqual(run.call_count, len(stages))
                self.assertEqual(run.call_args_list[0].args[0], ["lake", "env", "lean", "-j1", p.PROBE])
                if len(stages) == 2:
                    self.assertEqual(run.call_args.args[0], ["lake", "env", "lean", "-j1", "--run",
                                                           p.VERDICTS, str(folder / "probe.log")])
                for name, stage in zip(["probe", "checker"], stages):
                    saved = json.loads((folder / (name + ".json")).read_text())
                    self.assertEqual(saved["status"], getattr(stage, "returncode", 124))
                    self.assertEqual((folder / (name + ".err")).read_bytes(), stage.stderr or b"")


if __name__ == "__main__":
    unittest.main(verbosity=2)
