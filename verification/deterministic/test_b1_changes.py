"""Process-free public source and selection checks for the maintenance histories."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_changes as a
import b1_versions as v
import b1_coverage as c


class Changes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(patch.object(subprocess,"Popen",side_effect=AssertionError("unexpected command")))
        _,cls.matrix,panel = c.policies()
        cls.slots,_ = c.inventory(cls.matrix,panel,[])
        cls.files = {p:Path(p).read_bytes().decode() for p in v.HEADERS}
        cls.src = dict(commit="e"*40,files={p:dict(sha256=v.digest(s)) for p,s in cls.files.items()})
        cls.scope, cls.seeds, cls.versions = a.plan(cls.src,cls.matrix,cls.slots,cls.files)

    def test_history(self):
        self.assertEqual([len(self.scope["roles"]),len(self.seeds),len(self.versions)],[152,4,38])
        self.assertFalse(self.scope["bound"] or self.scope["acceptance"])
        seen = {}
        for role in self.scope["roles"]:
            s = role["slot"]
            pred = role["predecessor"]
            base = self.seeds[s["case"],s["history"]]
            self.assertEqual(s["history"]=="chronological" and role["ordinal"]!=0, pred is not None)
            if pred:
                self.assertEqual(seen[pred]["slot"]["arm"],s["arm"])
            self.assertEqual(role["before"],seen[pred]["after"] if pred else base["input"])
            self.assertNotEqual(role["before"],role["after"])
            seen[role["key"]] = role
            self.assertEqual(role["after"],seen[role["comparator"]]["after"])
            self.assertEqual(seen[role["comparator"]]["slot"]["arm"],"fresh")
        self.assertEqual(len(seen),152)
        for row in self.versions.values():
            self.assertTrue(all(a.paths(u,row["files"]) for u in row["translations"][1:]))
            self.assertFalse(row["production"]["compiled"])

    def test_stale_history(self):
        items = list(v.generate(self.files,self.src,self.matrix))
        for field,value in [("predecessor",None),("input","a"*64),("history","independent"),
                            ("case","edit-a"),("edits",[])]:
            stale = deepcopy(items)
            stale[-1][field] = value
            with patch.object(v,"generate",return_value=iter(stale)):
                with self.assertRaises(ValueError):
                    a.plan(self.src,self.matrix,self.slots,self.files)
        files = {**self.files,v.OWN:self.files[v.OWN]+"\n"}
        with self.assertRaisesRegex(ValueError,"identity"):
            a.plan(self.src,self.matrix,self.slots,files)

    def test_serial(self):
        rows = self.scope["roles"]
        routes = {r["key"]:dict(kind="driver",ordinal=0,wave=i+1,output=str(i),command=a.key(i))
                  for i,r in enumerate(rows)}
        routes["checkpoint-11"]=dict(wave=153)
        def verify():
            return a.scope(self.matrix,self.slots,self.src["commit"],routes)
        self.assertEqual(len(verify()["roles"]),152)
        for name,field,value in [("checkpoint-11","wave",152),(rows[1]["key"],"wave",1),
                                 (rows[1]["key"],"command",a.key(0)),(rows[2]["key"],"ordinal",1)]:
            with patch.dict(routes[name],{field:value}):
                with self.assertRaises(ValueError):
                    verify()
        with patch.dict(self.slots[rows[1]["key"]],controls=a.CONTROLS[:-1]):
            with self.assertRaisesRegex(ValueError,"slot"):
                verify()

    def test_unsuccessful_include(self):
        row = self.versions["edit-a","chronological","valid-substitute"]
        u = deepcopy(row["translations"][1])
        rejected = next(p for p in u["probes"] if not p[2])
        with self.assertRaisesRegex(ValueError,"source closure"):
            a.paths(u,{**row["files"],rejected[1]:"#pragma once\n"})
        u["probes"].remove(rejected)
        with self.assertRaisesRegex(ValueError,"probes"):
            a.paths(u,row["files"])

    def test_stage(self):
        tools = dict(checker="check",lean="lean",importer="theseus")
        with tempfile.TemporaryDirectory() as parent:
            for i,(case,h) in enumerate(self.seeds):
                d = Path(parent)/str(i)
                row = self.versions[case,h,"valid-substitute"]
                self.assertEqual(v.selected(self.files,case[-1].upper(),h),row)
                order = a.stage(row,d)
                self.assertEqual(order, row["importOrder"]+["InvEvidence"])
                with self.assertRaises(FileExistsError):
                    a.stage(row,d)
                for p in v.HEADERS:
                    self.assertEqual((d/p).read_bytes(),row["files"][p].encode())
                steps = list(a.recipe(row,d,tools))
                for write,read in zip(steps[:6:2],steps[1:6:2],strict=True):
                    self.assertEqual(write[1],[*read[1],"--write"])
                self.assertEqual([x[0] for x in steps[6:-1]],order)
                self.assertEqual(steps[-1],("kernel",["check","-v",*order]))
                self.assertEqual((d/"InvEvidence.lean").read_text(),a.evidence(row))
                self.assertEqual((d/"InvImport.lean").exists(),h=="chronological" and case=="edit-a")
            with self.assertRaises(ValueError):
                a.stage(self.versions["edit-b","independent","broken-substitute"],Path(parent)/"failed")

    def test_native_labels(self):
        row = self.versions["edit-b","independent","valid-substitute"]
        u = row["translations"][0]
        # Only a provenance parser test. These bytes have no proof or import authority.
        txt = f"""import Theseus.Declarations

-- Generated by theseus import
-- Clang Ubuntu clang version 22.1.2 (1ubuntu1)
-- Flags -x c++ --target=x86_64-pc-linux-gnu -std=c++20 -pedantic-errors -ffp-contract=off -fno-color-diagnostics -Iexamples/deterministic/b
-- Declarations SHA256 {v.digest("[]")}
-- {v.OWN} SHA256 {u['digests'][v.OWN]}
def Pair.invB : Theseus.Program :=
{{ funcs := [],
  records := [] }}
def Pair.invB_declarations : Theseus.Declarations Pair.invB :=
  ⟨[]⟩
"""
        def verify(text):
            return a.native_text(u,text,row["files"])
        self.assertEqual(verify(txt)["program"],"Pair.invB")
        for old,new in [("c++20","c++23"),("Pair.invB","Pair.invA"),("⟨[]⟩","⟨[1]⟩"),
                        ("-- Clang","-- Runtime"),(u["digests"][v.OWN],"b"*64)]:
            with self.assertRaises(ValueError):
                verify(txt.replace(old,new))

    def test_selection(self):
        row = self.versions["edit-a","chronological","valid-substitute"]
        info = dict(schema="theseus.vc-diagnostic/1",proof="probe",site="examples/deterministic/a/accumulator.hpp:16:37",
                    cause="none",obligation="closed",status="closed",rule="Version.selectedRead",residuals=0,
                    first=None,refutation=False,extraneous=0)
        def observed(value):
            return a.output(row,"InvResolution",a.encode(value).decode()+
                "\n'Version.resolved' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
        self.assertEqual(observed(info)["probe"],info)
        for k,v1 in [("refutation",True),("rule","Version.fallback"),("residuals",1),("site","other")]:
            with self.assertRaises(ValueError):
                observed(dict(info,**{k:v1}))
        for ax in ["sorryAx","propext"]:
            with self.assertRaises(ValueError):
                a.output(row,"InvResolution",a.encode(info).decode()+
                    f"\n'Version.resolved' depends on axioms: [{ax}]\n")


if __name__=="__main__":
    unittest.main()
