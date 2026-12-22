"""Public price arithmetic and source coverage. No campaign, reader submission or subprocess."""
from pathlib import Path
import sys
import unittest

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_impact as impact
from panel import impact as inspect


def cost(m,u):
    return dict(mechanical=dict(tokens=m),authored=dict(tokens=u))


def sample():
    groups={"body":["A","B","C"],"client":["A","D"]}
    panel=dict(selection=dict(material=groups),tokens={})
    panels={}
    for scope in impact.SCOPES:
        panel["tokens"][scope]=dict(panel=[80,92],inventory=[100,114],
            family={role:{f:[20,22] for f in fs} for role,fs in groups.items()})
        panels[scope]=dict(all=dict(combined=cost(99,111)),panel=dict(combined=cost(79,90),
            family={role:{f:cost(19,21) for f in fs} for role,fs in groups.items()}))
    return panel,panels


class Test(unittest.TestCase):
    def test_strict(self):
        p,x=sample()
        self.assertTrue(impact.demand(p,x)["sourceThreshold"])
        for v in (cost(80,91),cost(79,92),cost(80,92)):
            x["spans"]["panel"]["combined"]=v
            self.assertFalse(impact.demand(p,x)["sourceThreshold"])

    def test_same_families(self):
        p,x=sample()
        x["spans"]["panel"]["family"]["body"]["A"]=cost(19,22)
        x["replacement"]["panel"]["family"]["body"]["C"]=cost(20,21)
        r=impact.demand(p,x)
        self.assertEqual(r["robust"]["body"],["B"])
        self.assertFalse(r["sourceThreshold"])

    def test_material(self):
        p,x=sample()
        p["selection"]["material"]["client"]=["D"]
        self.assertFalse(impact.demand(p,x)["sourceThreshold"])
        del x["replacement"]["panel"]["family"]["body"]["B"]
        with self.assertRaisesRegex(ValueError,"matched family"):
            impact.demand(p,x)

    def test_unknown(self):
        rows={"a":impact.compare([0,3],[2,2]),"b":impact.compare([10,12],[11,12])}
        stats=impact.statistics(rows,0)
        self.assertEqual(stats["regressions"],["b"])
        self.assertEqual(stats["zeroBaselines"],["a"])
        self.assertEqual(stats["median"],-0.1)
        for pair in ([3,2],[False,1],[-1,5]):
            with self.assertRaises(ValueError):
                impact.compare(pair,[0,0])

    def test_stale_graph(self):
        with self.assertRaisesRegex(ValueError,"stale import Theseus/Logic/Guard"):
            inspect.imports({"Theseus/Logic/Guard.lean":["Theseus/Logic/GuardExit.lean"]},
                            ["Theseus.Logic.Guard"])

    def test_dependency_union(self):
        plan=dict(cases=[dict(id="item",link_module="B",attempts=[dict(module="A")]),
                         dict(id="item",link_module="C",attempts=[dict(module="A",adapter_module="D")])])
        parents={"B.lean":["A.lean"],"C.lean":["A.lean"],"D.lean":[],"A.lean":[]}
        self.assertEqual(inspect.reach(plan,parents),{"item":set(parents)})

    def test_query(self):
        p=impact.c.policies()[2]
        self.assertEqual(impact.c.digest(inspect.analyze().encode()),p["charges"]["Query.lean"])


if __name__=="__main__":
    unittest.main()
