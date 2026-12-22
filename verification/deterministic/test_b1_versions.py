"""Synthetic text tests for the two replacements and both edit histories."""
from pathlib import Path
import sys
import unittest
from copy import deepcopy
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_versions as v


def sample():
    return {v.D + file: value for file,value in {
        "accumulation.hpp": '#include "accumulator.hpp"\n#include "count.hpp"\n',
        "a/accumulator.hpp": "int get() const noexcept { return value; }\n",
        "b/owner.hpp": ("  int* ptr;\n  OwnerCell(int* initial) noexcept : ptr(initial) {}\n"
                        "  ~OwnerCell() noexcept { delete ptr; }\n  int* get() const noexcept { return ptr; }\n"
                        "  void reset(\n    delete ptr;\n    ptr = replacement;\n"),
        "count.hpp": ("return address != end.address;\ntemplate<class Iterator, class T>\nint hit_count(T key) {\n"
                      "  if (*it == key) ++hits;\n}\n\n// Materialize\n"),
        "ab/both.hpp": '#include "accumulation.hpp"\n#include "owner.hpp"\n',
        "ba/both.hpp": '#include "owner.hpp"\n#include "accumulation.hpp"\n',
    }.items()}


class Probe(unittest.TestCase):
    def setUp(self):
        self.guard = patch("subprocess.Popen", side_effect=AssertionError("no process launch"))
        self.guard.start()
        self.addCleanup(self.guard.stop)
        files = sample()
        self.row = {(side, h[0]):v.selected(files, side, h) for side in "AB" for h in v.HISTORIES}
        self.assertEqual(files, sample())

    def test_independent(self):
        for side,path,old,new in [("A",v.ACC,"value","value + 0"),("B",v.OWN,"ptr","*(&ptr)")]:
            base = sample()
            before = v.identity({"files":base,"roots":v.BASE[side][1],"policy":dict.fromkeys(v.POLICY,False)})
            base[path] = base[path].replace("return " + old + ";","return " + new + ";")
            item = self.row[side,"i"]
            self.assertEqual(item["files"], base)
            self.assertEqual(item["predecessor"], before)
            self.assertEqual(item["edits"], ["valid-substitute"])
            self.assertNotIn("InvImport",item["importOrder"])
            self.assertIn("Goal"+side+" Pair.inv"+side, item["lean"]["InvLink.lean"])
            self.assertIn("Maintenance.twice",item["lean"]["InvLink.lean"])

    def test_cumulative(self):
        a,b = self.row["A","c"], self.row["B","c"]
        self.assertIn("return value + 0;",a["files"][v.ACC])
        self.assertIn("if (*it == needle) hits = hits + 1;",a["files"][v.CC])
        self.assertIn("return address == end.address;",a["files"][v.CC])
        self.assertEqual(a["translations"][0]["roots"],[v.D+"a"])
        self.assertIn("InvImport",a["importOrder"])
        self.assertIn("attribute [local cpp_vc_rule]",a["lean"]["InvResolution.lean"])
        self.assertIn("theorem method : GoalA",a["lean"]["InvLink.lean"])
        self.assertIn("theorem replaced",a["lean"]["InvBinding.lean"])
        for text in ["int tag;","int* retired = ptr;","OwnerCell() noexcept {}","tag(0), ptr(start)", "return *(&ptr);"]:
            self.assertIn(text,b["files"][v.OWN])
        self.assertIn("part.slot = 1", b["lean"]["InvBinding.lean"])
        self.assertNotIn("GoalB", b["lean"]["InvLink.lean"])
        self.assertEqual(b["projections"]["client"],"Version.Ordered.AtB.link")
        self.assertNotEqual(a["predecessor"],self.row["A","i"]["predecessor"])
        self.assertNotEqual(b["predecessor"],self.row["B","i"]["predecessor"])

    def test_layout_and_inventory(self):
        b = self.row["B","c"]["lean"]["InvOrders.lean"]
        self.assertIn(".ok ⟨16,8,[(0,4),(8,8)]⟩",b)
        self.assertIn("cellKey ⟨s.tag,0⟩",b)
        self.assertIn("Unique.payload x",b)
        self.assertIn("Indexed.agreement",b)
        self.assertIn("exact Version.observe r.direct",b)
        self.assertIn("AtB\n",b)
        for (side,h),row in self.row.items():
            units = row["translations"]
            self.assertEqual([u["module"] for u in units],["Inv"+side,"InvAB","InvBA"])
            for u in units:
                self.assertEqual(u["digests"], {p:v.digest(row["files"][p]) for p in u["order"]})
            order = row["lean"]["InvOrders.lean"]
            self.assertEqual(order.count("theorem refuse"), 2+int(row["wide"]))
            for pos in ["AB","BA"]:
                self.assertIn("namespace At"+pos,order)
                self.assertIn("Maintenance.Twice Pair.inv"+pos,order)
            self.assertEqual(row["production"]["bound"],[])
            self.assertFalse(row["production"]["acceptance"])
            self.assertEqual(row["importOrder"][-2:],["InvOrders","InvResolution"])

    def test_refusal(self):
        for flag in ("ambiguous","shadow","unsupported","unknown"):
            files=sample()
            if flag=="ambiguous":
                files[v.ACC]+=files[v.ACC]
            elif flag=="shadow":
                files[v.D+"accumulator.hpp"]="x"
            elif flag=="unsupported":
                files[v.D+"ba/both.hpp"]+='#include <iostream>\n'
            else:
                files[v.ACC]=files[v.ACC].replace("value","other")
            with self.subTest(flag),self.assertRaises(ValueError):
                v.selected(files,"A","independent")
        for side,h in [("AB","independent"),("B","bogus")]:
            with self.assertRaises(ValueError): v.selected(sample(),side,h)

    def test_previous_identity(self):
        for (side,kind), row in self.row.items():
            state = dict(getter="original",policy=dict.fromkeys(v.POLICY,False),
                         roots=deepcopy(v.BASE[side][1]),files=sample())
            for change in row["edits"][:-1]:
                state = v.edit(state, side, change)
            self.assertEqual(v.identity(v.inputs(state)), row["predecessor"])
            replay = v.edit(state,side,"valid-substitute")
            self.assertEqual(replay["files"], row["files"])
            self.assertEqual(v.identity(v.inputs(replay)), row["input"])
            self.assertNotEqual(row["input"], row["predecessor"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
