"""Synthetic text tests for unchanged getters and both edit histories."""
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



class Original(unittest.TestCase):
    def setUp(self):
        block=patch("subprocess.Popen",side_effect=AssertionError("no launches"))
        block.start()
        self.addCleanup(block.stop)

    def test_handlers(self):
        seen=0
        for side in ("A","B"):
            for h in v.HISTORIES:
                cuts = v.CASES["edit-"+side.lower()]
                for e in cuts[:cuts.index("transitive-include")]:
                    row = v.selected(sample(),side,h,e)
                    self.assertEqual(row["getter"],"original")
                    self.assertIn("InvAudit",row["importOrder"])
                    self.assertIn("import GetterPlan",row["lean"]["InvCurrent.lean"])
                    self.assertEqual(row["importOrder"][-3:],["InvOrders","InvCurrent","InvAudit"])
                    self.assertNotIn("InvNegative.lean",row["lean"])
                    stale=bool(set(row["edits"]) & (set(v.POLICY)|{"change-layout","change-destructor-or-exception"}))
                    self.assertEqual(row["projections"]["plan"].endswith(".invalid"),stale)
                    self.assertEqual("theorem retained " in row["lean"]["InvCurrent.lean"],not stale)
                    self.assertEqual("theorem layoutReject" in row["lean"]["InvAudit.lean"],row["wide"])
                    for order in ("AB","BA"):
                        self.assertIn("Maintenance.Twice Pair.inv"+order,row["lean"]["InvOrders.lean"])
                    self.assertEqual(row["production"]["bound"],[])
                    seen+=1
        self.assertEqual(seen,26)

    def test_reject_and_retain(self):
        flags=v.selected(sample(),"A","independent","flags")
        combined=v.selected(sample(),"A","chronological","flags")
        self.assertIn("GetterPlan.carry",flags["lean"]["InvCurrent.lean"])
        self.assertNotIn("InvImport",flags["importOrder"])
        self.assertIn("InvImport",combined["importOrder"])
        self.assertIn("theorem changedOrder",combined["lean"]["InvAudit.lean"])
        self.assertIn("stalePolicy",combined["lean"]["InvCurrent.lean"])
        dtor=v.selected(sample(),"B","independent","change-destructor-or-exception")
        self.assertIn("apply staleLifetime",dtor["lean"]["InvCurrent.lean"])
        self.assertIn("sameBody",dtor["lean"]["InvAudit.lean"])

    def test_isolation(self):
        base=sample()
        for side in ("A","B"):
            for end in ("valid-substitute","transitive-include","broken-substitute"):
                row=v.selected(base,side,"independent",end)
                self.assertNotIn("InvCurrent",row["importOrder"])
                self.assertNotIn("InvAudit",row["importOrder"])
                self.assertNotIn("plan",row["projections"])
                self.assertEqual("InvNegative" in row["importOrder"],end!="valid-substitute")
        self.assertEqual(base,sample())

    def test_unknown(self):
        for e in ("change-layout","unlisted"):
            with self.assertRaises(ValueError):
                v.selected(sample(),"A","independent",e)

if __name__=="__main__":
    unittest.main(verbosity=2)
