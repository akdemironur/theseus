"""In-memory controls for the open stack static checks. No compiler invocations."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import runpy
import unittest
from unittest.mock import patch

checker = runpy.run_path(str(Path(__file__).with_name("open.py")))
path = checker["path"]
ENTRY = checker["ENTRY"]


class Open(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old, cls.text, _ = checker["load"](args.translations, args.entry)
        meter = runpy.run_path(str(checker["ROOT"] / cls.old["METER"]))
        cls.clean = {f:meter["strip_comments"](s, ".lean") for f,s in cls.text.items() if f.endswith(".lean")}
        cls.graph = checker["closure"](cls.clean)
        cls.answer = checker["projection"](cls.text)["answer"]

    def test_seal(self):
        original = Path.read_bytes
        with patch.object(Path, "read_bytes", lambda f:original(f) + (b"\n" if f == args.entry.absolute() else b"")):
            with self.assertRaisesRegex(ValueError, "source pin @OpenEntry"):
                checker["load"](args.translations, args.entry)

    def test_entry(self):
        source = self.text[ENTRY]
        for changed in [source + "\ndef extra := 1\n", source.replace("d6", "d16", 1),
                        source.replace("4:19", "4: 19", 1), source.replace("push_zero", "push_one", 1)]:
            with self.assertRaisesRegex(ValueError, "projected entry"):
                checker["projection"]({**self.text, ENTRY: changed})

    def test_roles(self):
        for source, illegal, error in [
            ("ParametricClient","StackProgram","role scope"),
            ("ParametricClient","OpenWitness","role scope"),
            ("OpenProvider","OpenClient","role scope"),
            ("OpenWitness","OpenModel","role scope"),
            ("OpenModel","Theseus.Library.Execution","execution scope"),
            ("EntryLink","StackProvider","unknown module"),
            ("OpenOutcome","OpenClientControls","outcome scope"),
            ("OpenOutcome","EntryAudit","outcome scope"),
            ("OpenAudit","ProjectEntry","downstream audit scope"),
            ("OpenControls","EntryAudit","downstream audit scope"),
        ]:
            f = path(source)
            with self.subTest(source=source, illegal=illegal), self.assertRaisesRegex(ValueError, error):
                checker["closure"]({**self.clean, f:"import " + illegal + "\n" + self.clean[f]})
        f = path("EntryAudit")
        for module in ["ProjectEntry","OpenAudit","StackProgram"]:
            with self.subTest(module=module), self.assertRaisesRegex(ValueError, "downstream audit scope"):
                checker["closure"]({**self.clean, f:self.clean[f].replace("import " + module, "")})

    def test_site(self):
        for m, before, after, why in [
            ("OpenModel","end BitStack", "def answer : Int := 20120111\nend BitStack","model minus"),
            ("OpenModel","xs.length < 2", "xs.length < 3","model minus"),
            ("OpenClient","def answer", "theorem prepass : True := trivial\ndef answer","client site"),
            ("OpenClient","cpp_client", "try assumption\n  cpp_client","client site"),
            ("OpenProvider","cpp_verify", "try decide\n  cpp_verify","provider site"),
            ("OpenWitness","1024", "2048","witness site"),
            ("OpenLink"," entry entryBody", "","link site"),
            ("OpenOutcome","cpp_finite_outcome linked with witness","exact linked.exactResult witness","classification site"),
        ]:
            f = path(m)
            with self.subTest(m=m), self.assertRaisesRegex(ValueError, why):
                checker["inputs"]({**self.text, f:self.text[f].replace(before,after)}, self.answer)

    def test_registered_inputs(self):
        for m, before, after, why in [
            ("ParametricClient","scoped macro_rules","macro_rules","registration"),
            ("ParametricClient","case entry => assumption","case entry => exact saved","entry proof"),
            ("ProjectEntry","projectBody BitStack.program","projectBody alternative","projection adapter"),
            ("ProjectEntry","let [fn]",'if alternate then pure "stack_open"\n  let [fn]',"library marker"),
            ("EntryLink","p.funcs.filter","other.filter","entry proof"),
            ("EntryLink","def mainFn","attribute [simp] witness\ndef mainFn","registration"),
            ("FiniteOutcome","theorem onlyWitnessed","def bypass := 20_120_111\ntheorem onlyWitnessed","library marker"),
            ("OpenAudit","checkScope env modules","pure ()","audit coverage"),
            ("EntryAudit","projectBody duplicate","projectBody header","entry audit checks"),
            ("EntryAudit","result := .bool","result := .int","entry audit checks"),
            ("EntryAudit","#print axioms projected","#print axioms noEntry","entry audit checks"),
            ("EntryAudit","checkPass env independent","checkPass env []","entry audit exclusions"),
            ("EntryAudit","checkParts env [`ProjectEntry]","checkParts env []","entry audit exclusions"),
        ]:
            f = path(m)
            with self.subTest(m=m), self.assertRaisesRegex(ValueError, why):
                checker["surface"]({**self.clean, f:self.clean[f].replace(before,after)}, self.graph)

    def test_missing_charge(self):
        sites = json.loads(self.text[self.old["SITES"]])
        sites = {m:v for m,v in sites.items() if m in self.old["FINITE"] + checker["PREVIOUS"]}
        sites.update(json.loads(self.text[checker["SITES"]]))
        words = {f:[1]*len(s.splitlines()) for f,s in self.clean.items()}
        for module, before, after in [
            ("OpenClient","11:H:scope","11:S:setup"), ("ProjectEntry","20:T:emitter","20:S:setup"),
            ("ParametricClient","12:T:entry","12:S:setup"), ("FiniteOutcome","13:P:outcome","13:S:setup"),
            ("EntryAudit","14:P:projected","14:Z:projected"), ("EntryAudit","39:Z:scope","39:S:setup"),
        ]:
            with self.subTest(module=module), self.assertRaisesRegex(ValueError, "missed support"):
                checker["partition"](self.old, {**sites,module:sites[module].replace(before,after)}, words, {})
        del sites["EntryLink"]
        with self.assertRaisesRegex(ValueError, "module coverage"):
            checker["partition"](self.old, sites, words, {})

    def test_cost(self):
        report = checker["report"](args.translations, args.entry)
        self.assertFalse(report["acceptance"])
        self.assertIsNone(report["firstAttempt"])
        self.assertEqual(report["projection"]["rows"], 36)
        self.assertEqual(report["legacyRecognition"], {"OpenProvider":False,"OpenClient":False})
        self.assertEqual(report["previousPositiveWithSupport"]["authored"]["tokens"], 5933)
        for label, expected in [("positive",461), ("adapters",490), ("engine",5515),
                                ("positiveWithSupport",6466), ("beforeEntryAudit",7162),
                                ("entryAudit",105), ("allReviewed",7267)]:
            self.assertEqual(report[label]["authored"]["tokens"], expected)
        for kind, count in report["allReviewed"].items():
            for unit, n in count.items():
                self.assertEqual(n, report["beforeEntryAudit"][kind][unit] +
                                 report["entryAudit"].get(kind,{}).get(unit,0))
        scopes = report["scopes"]
        self.assertEqual(scopes["projectBeforeEntryAudit"]["tokens"], 231510)
        self.assertEqual(scopes["allProject"]["tokens"], 231794)
        for field in ["bytes","tokens","lines","files"]:
            self.assertEqual(scopes["provider"][field]+scopes["addClient"][field], scopes["union"][field])
            self.assertEqual(scopes["client"][field]+scopes["addProvider"][field], scopes["union"][field])
        guide = (checker["HERE"] / "open.md").read_text()
        for link in re.findall(r"\]\(([^)]+)\)", guide):
            self.assertTrue((checker["HERE"] / link.split("#")[0]).is_file(), link)
        table = [line.strip("|").split("|") for line in guide.splitlines() if line.startswith("| ")][1:]
        prices = {**report, **report["modules"]}
        labels = checker["POSITIVE"] + ["positive"] + checker["ADAPTERS"] + [
            "engine","positiveWithSupport","previousPositiveWithSupport","controls","audit",
            "beforeEntryAudit","entryAudit","allReviewed"]
        for label, row in zip(labels, table, strict=True):
            expected = [prices[label].get(k, {}).get("tokens",0) for k in ["mechanical","authored","total"]]
            self.assertEqual(list(map(int,row[1:])), expected + [prices[label]["total"]["lines"]], label)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("translations", type=Path)
    parser.add_argument("entry", type=Path)
    args = parser.parse_args()
    unittest.main(argv=["test_open.py"], verbosity=2)
