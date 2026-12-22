"""Synthetic observations only. No compiler, supervisor or historical reader."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import availability as a


class Availability(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.worker = a.P+"Example"
        self.mod = "Theseus.Applications.OwnerBasic"
        self.old = "Theseus.Applications.Owner.giveUp"
        prefix = "import "+self.mod+"\nnamespace InvokeCases\n"
        command = "cpp_invoke Example"
        self.sources,self.labels = {},{}
        self.add(self.worker, prefix+command+"\n\nend InvokeCases\n")
        self.helper = self.add(self.mod,"namespace Theseus.Applications.Owner\ntheorem giveUp : True := trivial\n")
        claim = dict(type=[],value=[],rejected=[self.old],lines=[3,3],registrations=[])
        record = dict(imports={self.worker:["Init",self.mod],self.mod:[]},externalSourceModules=[],
                      claims={"InvokeCases.Example.caller":claim},registrationKeys=["cpp_operation"],
                      registrations=[dict(module=self.mod,name="unused",role="label")])
        self.case = {"workers":{"Example":dict(line=3,command=command,manualPrefix=prefix,providers=[])},
                     "invoke-Example":record,"explicit-Example":deepcopy(record)}
        self.record = record

    def add(self, mod, text):
        path = self.root/(mod.replace(".","/")+".lean")
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(text)
        digest = sha256(path.read_bytes()).hexdigest()
        self.sources["invoke/"+mod if mod==self.worker else mod] = dict(
            sha256=digest,patterns={},generated=False)
        self.labels[path.relative_to(self.root).as_posix()] = (digest,[(1,len(text.splitlines()),"proof")])
        return path

    def examine(self):
        return a.stage(self.root,"Example",self.case,self.sources,self.labels,{})

    def test_exposure_without_dependency(self):
        row = self.examine()
        self.assertEqual(row["excludedButVisible"],[self.old])
        self.assertEqual(row["exposure"],"legacy")
        self.assertEqual(row["callbacks"]["labelsOutsideClaims"],["unused"])

    def test_changed_source_keeps_gap(self):
        self.helper.write_text("namespace Theseus.Applications.Owner\n")
        row = self.examine()
        self.assertEqual(row["stale"],[self.mod])
        self.assertEqual(row["exposure"],"unresolved")

    def test_no_unattributed_prefix(self):
        self.case["workers"]["Example"]["manualPrefix"] += "theorem hint : True := trivial\n"
        with self.assertRaisesRegex(ValueError,"outside command"):
            self.examine()

    def test_missing_exclusion(self):
        for arm in ("invoke","explicit"):
            next(iter(self.case[arm+"-Example"]["claims"].values()))["rejected"].clear()
        with self.assertRaisesRegex(ValueError,"predecessor"):
            self.examine()

    def test_direct_leak(self):
        for arm in ("invoke","explicit"):
            next(iter(self.case[arm+"-Example"]["claims"].values()))["value"].append(self.old)
        with self.assertRaisesRegex(ValueError,"predecessor"):
            self.examine()

    def test_extra_explicit_hint(self):
        next(iter(self.case["explicit-Example"]["claims"].values()))["value"].append("proof")
        with self.assertRaisesRegex(ValueError,"arm discrepancy"):
            self.examine()

    def test_hidden_registration(self):
        self.record["registrations"].clear()
        with self.assertRaisesRegex(ValueError,"arm discrepancy"):
            self.examine()

    def test_source_span_follows_registration_owner(self):
        for arm in ("invoke", "explicit"):
            self.case[arm+"-Example"]["registrations"][0]["lines"] = [2, 2]
        def details():
            row = a.stage(self.root, "Example", self.case, self.sources, self.labels, {}, True)
            return row["callbacks"]["entries"][0]
        self.assertEqual(details()["overlappingSpans"], [(1, 2, "proof")])
        self.helper.write_text("namespace Changed\n")
        self.assertEqual(details()["sourceStatus"], "source-drift")
        self.assertEqual(details()["overlappingSpans"], [])

    def test_duplicate_name_in_both_arms(self):
        for arm in ("invoke", "explicit"):
            reg = self.case[arm+"-Example"]["registrations"]
            reg.append(dict(reg[0]))
        with self.assertRaisesRegex(ValueError, "ambiguous registration name"):
            self.examine()

    def test_unowned_hook_in_both_arms(self):
        for arm in ("invoke", "explicit"):
            self.case[arm+"-Example"]["registrations"][0]["module"] = "Detached"
        with self.assertRaisesRegex(ValueError, "registration origin"):
            self.examine()

    def test_unknown_callback_in_both_arms(self):
        for arm in ("invoke", "explicit"):
            claim = next(iter(self.case[arm+"-Example"]["claims"].values()))
            claim["registrations"].append("unreviewed")
        with self.assertRaisesRegex(ValueError, "registration origin"):
            self.examine()

    def test_detached_module(self):
        for arm in ("invoke","explicit"):
            self.case[arm+"-Example"]["imports"]["Unexpected"]=[]
        with self.assertRaisesRegex(ValueError,"unreachable"):
            self.examine()

    def test_review_gap(self):
        self.labels[self.helper.relative_to(self.root).as_posix()][1][0]=(1,1,"proof")
        with self.assertRaisesRegex(ValueError,"incomplete spans"):
            self.examine()

    def test_untrusted_receipt(self):
        with self.assertRaisesRegex(ValueError,"unreviewed observation"):
            a.pinned(self.helper,a.AB)


if __name__=="__main__":
    unittest.main()
