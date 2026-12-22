"""Synthetic closing observations. No subprocess or public trial."""
from copy import deepcopy
from pathlib import Path
import sys
from types import SimpleNamespace as Node
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_outcomes as x
from b1_coverage import key as h
import test_b1_complete as closing
import test_b1_invoke as invoke
import test_b1_specification as spec
import test_b1_substitution as libraries


def invocation():
    obj=invoke.Adapter()
    try:
        obj.setUp()
        obj.fixture()
        return obj.verify()
    finally:
        obj.doCleanups()


def evidence():
    matrix=x.c.policies()[1]
    slots={"slot/"+s["slot"]:s for s in x.c.slots(matrix,[])}
    counters=closing.Incremental().counters()
    edits=dict(series=dict(measured=dict(counters=counters)))
    joins=dict(review=h(edits),positiveMedians=True)
    ctx=Node(approved=dict(review=h("review")),src=dict(commit="a"*40),inspections={},slots=slots,edits=edits,
             decision=dict(publicMet=True, transfer=dict(publicMet=True)))
    records,projected={},{}
    def group(row):
        return {k:s for k,s in slots.items() if s["row"]==row}
    def add(keys, data):
        owner=next(iter(keys))
        records[owner]=Node(checked=Node(result=data))
        for k in keys:
            s=slots.get(k.removeprefix("confirm/"),{})
            projected[k]=dict(status="checked",receipt=h(owner),owner=owner,policy=h(s),result=h(data),
                              **{field:[[n,h([k,n])] for n in s.get(field,[])] for field in ("controls","replay")})
    selected=set(sum(matrix["outcomes"].values(),[])+matrix["mandatoryTheorems"]+matrix["sharedTrial"])
    for k,s in slots.items():
        if s["row"] in selected:
            add([k],dict(key=k,case=s["case"],observation=h(k)))
    for row in ("composition","substitution"):
        entries=group(row)
        claims=libraries.b.claims(list(entries.values()),*libraries.roots(row))
        add(entries,dict(schema=libraries.b.SCHEMA,row=row,conclusions=claims))
    def kernel(p):
        return dict(pid=p,worker=p+10,job=str(p),output=str(p),identity=h(p),log=str(p),batch=1,
                    exit=0,exec_ns=p,alive_ns=p+10)
    add(group("overlap"),dict(witnessArm="pair",witness=dict(first=kernel(1),second=kernel(2),overlap_ns=9)))
    for k,s in group("overlap").items():
        if s["arm"]!="serial" and s["arm"]!="one":
            projected[k].update(status="not-started",controls=[],replay=[])
    add(["a5-check"],dict(overlap=True))
    add(group("invoke"),invocation())
    raw=spec.registrations()
    report=dict(schema=spec.s.SCHEMA,arms=[],**spec.s.adjudicate(raw))
    for k,e in zip(group("specification"),raw,strict=True):
        report["arms"].append(dict(key=k,receipt=h(k),reports=e["selected"],acknowledgements=1,
                                   assumptions=e.get("prints",{})))
        add([k],report)
    for k in group("specification"):
        projected[k]["result"]=h(report)
    add(["public-score"],dict(observation=h("public-score"),status="public-prerequisite",
        schema="theseus.b1-score/1",event=dict(kind="public-score",data=dict(stack="recorded"),evidence=h("first"))))
    auto,=group("automatic")
    add(["confirm/"+auto],dict(original=h("first"),unresolved=[]))
    add(["root-replays"],dict(replay=True))
    add(["fresh-aggregate"],dict(aggregate=True))
    for k,s in group("packages").items():
        schema="theseus.b1-plain-lake/1" if s["arm"]=="plain-lake" else "theseus.b1-source-package/2"
        add([k],dict(schema=schema,key=k,case=s["case"],observation=h(k),status="checked-observations",
                     target=s["case"],installationOrder=["A"],includeOrders={},normal={"caller":7},
                     claims=["proof"],children=2,moduleAcknowledgements=1,individuallyFresh=False,ordinaryCredits=0))
    modules="OwnerDestroy Reset Replace OwnerTransfer OwnerProvider".split()
    comparison=dict(omittedMs=8,revalidationMs=9,priorObjects=[[m,h(m)] for m in modules],
                    changedSources=["a"],changedNative=["a.cpp"],claims=["outcome"],mismatch="changed")
    arms=[dict(key=k,arm=s["arm"],stages=[step])
          for (k,s),step in zip(group("workflow").items(),("graph-Edit-replay","rebuild"),strict=True)]
    add(group("workflow"),dict(schema="theseus.b1-workflow/1",arms=arms,shared=["bad"],comparison=comparison,
                               prerequisites={k:records[k].checked.result for k in group("packages")}))
    return ctx,projected,records,joins


class Verdicts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=evidence()

    def setUp(self):
        self.ctx,self.projected,self.records,self.joins=deepcopy(self.data)

    def check(self):
        return x.summarize(self.ctx,self.projected,self.records,self.joins)

    def first(self,row):
        return next(k for k,s in self.ctx.slots.items() if s["row"]==row)

    def get(self,k):
        return self.records[self.projected[k]["owner"]].checked.result

    def rebind(self,k):
        for r in self.projected.values():
            if r["owner"]==self.projected[k]["owner"]:
                r["result"]=h(self.get(k))

    def inspect(self,tag):
        result=self.check()[tag]["inspection"]
        rows={n:dict(report=h([tag,n]),met=True) for n in result["missing"]}
        self.ctx.inspections[tag]=x.Inspection(result["scope"],rows)
        return rows

    def test_missing_independent_work(self):
        r=self.check()
        self.assertEqual([k for k,v in r.items() if v["status"]!="met"],["4","7"])
        self.assertEqual(r["4"]["missing"],["award","erase","queue","unique","combined"])
        self.assertEqual(r["7"]["missing"],["isolated","aggregate","individual"])
        self.assertEqual(len(r["1"]["notStarted"]),3)
        self.assertEqual([r["1"]["details"][k] for k in ("arm","nanoseconds")],["pair",9])
        self.assertEqual([len(r["theorem/"+n]["evidence"]) for n in ("joint","transport","reuse")],[18,8,40])
        self.assertEqual(len(r["shared"]["evidence"]),16)
        self.inspect("4")
        self.inspect("7")
        self.assertEqual({v["status"] for v in self.check().values()},{"met"})

    def test_unqualified_or_crossed_review(self):
        self.inspect("4")["erase"]["met"]=False
        self.assertEqual(self.check()["4"]["failed"],["erase"])
        self.ctx.approved["review"]=h("other")
        with self.assertRaisesRegex(ValueError,"inspection scope"):
            self.check()

    def test_missing_or_limited(self):
        self.projected.pop(self.first("editor"))
        self.projected[self.first("map")]["status"]="partial"
        self.projected[self.first("packages")]["status"]="failed"
        self.projected.pop(self.first("joint"))
        r=self.check()
        self.assertEqual(r["3"]["status"],"incomplete")
        self.assertEqual(r["theorem/joint"]["status"],"incomplete")
        self.assertEqual([r[t]["status"] for t in ("2","7","integrated")],["failed"]*3)
        self.assertEqual(r["theorem/transport"]["status"],"met")

    def test_wrong_binding(self):
        self.projected[self.first("map")]["replay"].pop()
        with self.assertRaisesRegex(ValueError,"outcome replay"):
            self.check()

    def test_parallel(self):
        k=self.first("overlap")
        w=self.get(k)["witness"]
        w["second"]["worker"]=w["first"]["pid"]
        self.rebind(k)
        with self.assertRaisesRegex(ValueError,"workers"):
            self.check()
        w["second"].update(worker=12,exec_ns=11)
        self.rebind(k)
        with self.assertRaisesRegex(ValueError,"window"):
            self.check()

    def test_unchanged_invocation(self):
        k=self.first("invoke")
        rows=self.get(k)["rows"]
        self.assertEqual([s["normal"] for s in x.invocation_outcome(rows)],[42,17,0,20,7])
        for edit in (lambda r:r.pop(),lambda r:r.reverse(),lambda r:r[1].update(residuals=1),
                     lambda r:r[2].update(qualification=True),lambda r:r[6]["roleNames"].pop(),
                     lambda r:r[5].update(profileInput="specification-only"),
                     lambda r:r[9]["exports"]["InstallScopeCombined"]["providers"].pop()):
            bad=deepcopy(rows)
            edit(bad)
            with self.assertRaises(ValueError):
                x.invocation_outcome(bad)

    def test_public_counterexample(self):
        k="public-score"
        self.get(k)["event"]["data"]["stack"]="miss"
        self.rebind(k)
        with self.assertRaisesRegex(ValueError,"first result"):
            self.check()
        self.ctx.decision["transfer"]["publicMet"]=False
        self.ctx.decision["publicMet"]=False
        self.assertEqual(self.check()["6"]["status"],"failed")

    def test_first_only(self):
        k="confirm/"+self.first("automatic")
        self.get(k)["original"]=h("retry")
        self.rebind(k)
        with self.assertRaisesRegex(ValueError,"original public"):
            self.check()

    def test_unproven_notice(self):
        self.assertEqual(self.check()["5"]["details"],dict(proofs=14,notices=5,unresolvedEquivalence=[]))
        k=self.first("specification")
        self.get(k)["arms"][0]["reports"][0]["checked"]=False
        for name in self.projected:
            if self.ctx.slots.get(name,{}).get("row")=="specification":
                self.rebind(name)
        with self.assertRaisesRegex(ValueError,"debit evidence"):
            self.check()

    def test_both_include_orders(self):
        k=self.first("composition")
        self.get(k)["conclusions"]["ordered"][-1]["links"].reverse()
        self.rebind(k)
        with self.assertRaisesRegex(ValueError,"include orders"):
            self.check()

    def test_relink(self):
        k=self.first("workflow")
        self.assertEqual(len(self.check()["integrated"]["details"]["retained"]),5)
        self.get(k)["comparison"]["priorObjects"].pop()
        self.rebind(k)
        with self.assertRaisesRegex(ValueError,"retained B"):
            self.check()

    def test_changed_installation(self):
        k=self.first("packages")
        self.get(k)["normal"]["caller"]=8
        self.rebind(k)
        with self.assertRaisesRegex(ValueError,"installation comparison"):
            self.check()

    def test_replay_binding(self):
        self.inspect("7")
        self.projected["root-replays"]["receipt"]=h("another run")
        with self.assertRaisesRegex(ValueError,"inspection scope"):
            self.check()
        self.projected.pop("root-replays")
        with self.assertRaisesRegex(ValueError,"unused inspection"):
            self.check()

    def test_package_transfer(self):
        k=self.first("packages")
        self.projected[k]["receipt"]=h("other")
        with self.assertRaisesRegex(ValueError,"package receipt"):
            self.check()


if __name__=="__main__":
    unittest.main(verbosity=2)
