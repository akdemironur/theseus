"""Explicit and searched Mini charges on the same source invocations and caller."""
import b1_projected_laws as l
from b1_projected_laws import Reviewed,read,chunk,unique,prints,add,PARTS,b,need,same

PINS={
    "tests/framework/Potential.lean":"0c359eccc56a074631cd428b9242546689952b9bfcd1e5c6f3ae1545a062f239",
    "tests/framework/PotentialBounds.lean":"60dd29ee664b0c8fa8fb4c1149a361fba0b2ca0c18c98a3594bf3ed894a127de",
    "Theseus/Framework/Potential.lean":"b0d0dbf798e7b19b67829d99e0f589e3ba8dbd4a002bea393173a78c0fe6286d",
    "Theseus/Library/Mini/GrowRules.lean":"e40ec5e9e2a29f7dd83777fb4d0c42cd46a6e49fb3b22b51e14412ac578448b5",
    "Theseus/Library/Mini/PushRules.lean":"b83f4b09b189e89905a6dd765411688a1caff84cb166984278f0ff3f370be832",
    "Theseus/Library/Mini/ReserveRules.lean":"aafc7e9f76d9e9fad99b8350a6b51a38bcd1828772bda21cb2b9093eac99ab81",
    "Theseus/Library/Mini/RelocateRules.lean":"5b27be3d7b943f56b88dedcc4a1b8e97af1c42c39477cd30f5aace27a70b344b",
    "Theseus/Library/Mini/DestroyRules.lean":"ccb667e7f8a1b344c0c6e5a41ac4e3447950e501491f43ef9311584c35ef1cf2",
    "Theseus/Library/Mini/Program.lean":"fd29971e8adfccd69d2023336c077f9fea8a6e8ef7f6728483a47d2787f21615",
    "Theseus/Inputs/Mini.lean":"fd2d046816f76333b6af4f4cb9526710ec4430ccf8831df0599edc6050f72ffd",
    "Theseus/Library/Mini/Library.lean":"13af97f556f4fbca4a2d398cd9ce9fb188407881bc9486ff18c84fecbc4a1587",
    "Theseus/Library/Mini/Witness.lean":"5d213a7346401f31cc03d3643d93602523913c3daba422ba2589c583f0f8716d",
    "Theseus/Library/Mini/ClientSource.lean":"d9278043825c344adac8daab0b6e4ba9a6ca3c27f790ba82b56e8f0bb929c17b",
    "Theseus/Library/Mini/ClientLink.lean":"3a2e8f377220ed6fd50719544eaa9ead12fcb551e9010713a988f5e7179ba71a",
    "Theseus/Library/Mini/Implementation.lean":"d00303b13b3e93f4c9680645640926100cb5acb2a64fc2af4ef9c0487071392f",
    "examples/library/vector.cpp":"4afaa6b6a1f7b351c3bccb99019ccb0b5a30a36d446f56acac49b422ccad61a5",
    "examples/library/mini_vector.hpp":"6bdb9700f7ca5760cf7d9afcd153eac5f727047cc94675fa39fa048997fac82b",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
}

ENGINE="Theseus.Framework.Potential"
P=ENGINE+"."
M="Theseus.Library.Mini."
S="Theseus.Tests.MiniPotential."
INPUT,BOUNDS,NEG,AUDIT="AllowanceInput AllowanceBounds AllowanceControls AllowanceAudit".split()
MANUAL,SEARCH="explicit","bounded-enumeration"
BODY="tests/framework/Potential.lean"
LIMITS="tests/framework/PotentialBounds.lean"
METERED={"growRule":("Grow.implementation","measureCopy"),"pushRule":("Push.implementation","measurePush"),
         "reserveRule":("Reserve.implementation","measureReserve"),"moveRule":("Relocate.implementation","measureMove"),
         "destroyRule":("destructor","measureDestroy")}


def method(arm):
    return {MANUAL:"manual",SEARCH:"automatic"}[arm]


def with_law(text,arm):
    return text if arm==SEARCH else unique(text,"automatic","manual")


class Potential(Reviewed):
    SELF=b.BASE+"b1_potential.py"
    ROW="potential"
    SITES=["growth"]
    ARMS=[MANUAL,SEARCH]
    POLICY="387a565772b98b689c5514346c235307324b73a66bd2bfce82db488eb749734b"
    MEASURED,AUDIT=INPUT,AUDIT
    PINS=PINS
    EMBEDDED={M+"Library":["examples/library/mini_vector.hpp"],
              M+"Program":["examples/library/vector.cpp","examples/library/mini_vector.hpp"]}

    def support(self):
        graph={}
        add(graph,ENGINE,True)
        for mod in ("ClientLink","Witness","GrowRules"):
            add(graph,M+mod)
        add(graph,PARTS)
        return graph,{}

    def endpoints(self,slot):
        return dict(transition=[S+r for r in METERED],
                    potential=[S+r for r in ("phi",method(slot["arm"]),"criterion","least","matched")],
                    telescope=[P+"Path.telescope",S+"sequence",S+"accounting",S+"client"])

    def controls(self,slot):
        return {"proof:underpaid-unchanged-failure":[S+"underpaid",S+"clipped"],
                "proof:spliced-endpoint":[S+"spliced"]}

    def archives(self,site):
        return [BODY,LIMITS]

    def sections(self,site,arm):
        text=read(PINS,BODY)
        automatic=arm==SEARCH
        choose=chunk(text,"def derived ","def fixed ") if automatic else """def derived : Coeff := (3,2)

theorem coefficients : derived = (3,2) := rfl

"""
        justify=(chunk(text,"theorem enumerated ","theorem manual ")+
                 chunk(text,"theorem automatic ","/- The original postcondition")
                 if automatic else chunk(text,"theorem manual ","theorem automatic "))
        return dict(potential=text[:text.index("def derived ")],coefficients=choose,
            allowances=chunk(text,"def fixed ","variable {n cap k"),
            transition=chunk(text,"variable {n cap k","theorem enumerated "),selection=justify,
            observation=chunk(text,"/- The original postcondition","/-- Add the bill"),
            indexedRules=with_law(chunk(text,"/-- Add the bill","/-- The projected call sites"),arm),
            sequenceProof=with_law(chunk(text,"/-- The projected call sites","theorem underpaid"),arm),
            reports="\nend Theseus.Tests.MiniPotential\n"+
                prints([S+n for n in [method(arm),*METERED,"sequence","accounting","client"]]))

    def body(self,site,arm):
        text=read(PINS,BODY)
        limits=read(PINS,LIMITS)
        limits=with_law(unique(limits,"import Potential","import "+INPUT),arm)
        limits=limits[:limits.index("#print axioms")]+"end Theseus.Tests.MiniPotential\n"
        limits+=prints([S+n for n in ["necessary","criterion","least","rejectFirst","rejectSecond","matched"]])
        ctrl=text[text.index("theorem underpaid"):]
        if arm==MANUAL:
            ctrl=unique(ctrl,"enumerated selected _,enumerated selected _","manual _,manual _")
        ctrl=("import "+BOUNDS+"\nnamespace Theseus.Tests.MiniPotential\n"+
              "open Framework.Potential Library Library.Mini Logic Logic.Indexed\n\n"+ctrl+
              prints([S+n for n in ("underpaid","spliced","clipped")]))
        return {INPUT:"".join(self.sections(site,arm).values()),BOUNDS:limits,NEG:ctrl}

    def boundary(self,case,site,arm):
        same(case["native"],{},"only embedded Mini declarations")
        front=b.links.restrict(INPUT,case["graph"],case["native"])["graph"]
        need(set(self.EMBEDDED)|{ENGINE,M+"ClientLink",M+"Witness"} <= set(front),"incomplete Mini inputs")
        need(not set(case["graph"]) & {"Potential","PotentialBounds","PotentialAudit"},"old audit imported")
        need(not set(front) & {BOUNDS,NEG,AUDIT},"control used in positive proof")
        same(case["order"][0],ENGINE,"local potential engine")

    def evidence(self,site,arm):
        chosen=S+method(arm)
        search=[S+"enumerated",S+"selected",P+"search",P+"found"]
        forbidden=[S+"manual"] if arm==SEARCH else [S+"automatic",*search]
        manual=[S+"explicit"]+(search if arm==SEARCH else [])
        absent=[M+"clientVerified",M+"Caller.complete",M+"witness",S+"client"]
        checks=[
            [S+"accounting",absent+forbidden,[S+"sequence",chosen,P+"Path.telescope",M+"input"]],
            [chosen,absent+forbidden+[S+"sample",S+"coefficients"],manual],
            [S+"criterion",absent+[S+"sample"],[S+"explicit",S+"necessary"]],
            [S+"least",absent+forbidden+[S+"sample"],[chosen,S+"necessary"]],
            [S+"matched",absent,[S+"coefficients"]],
            [S+"client",forbidden,[S+"sequence",M+"clientVerified",M+"witness",M+"Caller.complete",
                                   M+"clientEntry",M+"implementation",M+"program"]],
            [S+"underpaid",absent,[P+"unchanged"]],
            [S+"spliced",absent+forbidden,[P+"Path.tail",P+"Path.starts",S+("enumerated" if arm==SEARCH else "manual")]],
            [S+"clipped",absent,[P+"Paid",S+"quote"]],
        ]
        for rule,(impl,observer) in METERED.items():
            checks.append([S+rule,absent+forbidden+[S+"accounting",S+"sample"],
                           [M+impl,S+observer,M+"program",M+"linked",S+"attach",chosen,
                            "Theseus.Logic.Indexed.Rule",S+"Measured"]])
        return checks,[],[[[name],forbidden,[]] for name in (INPUT,BOUNDS,NEG)]


assign=Potential()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
