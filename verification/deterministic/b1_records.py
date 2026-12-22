"""Projection support for the two declaration roles of the public dependency record."""
from pathlib import Path
import re
import sys

import b1_projected_laws as l
import b1_projection as b
import b1_transport as t
from b1_projection import BASE, ROOT, cov, same, need
from b1_projected_laws import chunk, unique, prints

SELF = BASE+"b1_records.py"
PRE, SOURCE, MEASURE, PEER, NEG, AUDIT = "RoleInputs RoleSource RoleMeasured RolePeer RoleNegative RoleAudit".split()
D = "Theseus.Framework.Dependencies"
F = D+".Fact."
R = "Theseus.Framework.Revalidate."
EDIT = "tests/framework/edits/"
PINS = {
    "lean-toolchain":"8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "verification/deterministic/pair/edits.py":"9a01a263784b00c0c33b27f8544f9842bdd2fdac9ce6d6690ceb1133fc23ba0b",
    "Theseus/Framework/Dependencies.lean":"2be8678be209e8462dc44bc14aa3058d8058a16eb89d084bf1bf8f8d5a288745",
    "Theseus/Framework/Binding.lean":"bac7a55538c7d4836ba2862b6917f46a9771d115466d435cec61bd181be1ca8b",
    "Theseus/Framework/Revalidate.lean":"e815c27eda003e72b2960ceb63d4dc8c8d93314c2ddd87120a48e293904167a0",
    "tests/framework/Shift.lean":"d3c3f32cda6eeb0fbecafec3d59dd0eebccf68afa6bc567b859ccdca5975d3d1",
    "tests/framework/LinkedShift.lean":"2589427d16721600e9c302b01bcd95dbad1086b7684216a43ce2a5f8536243cd",
    "tests/framework/Transported.lean":"6d3ea8de0c6a788bcfd861ff3055ee7949c6cbf25c08a12165aed20e5b4cecca",
    "tests/framework/edits/ReuseCount.lean":"c65d0b56ad5af5da9306775b7d5e74ce71e4facb3adb47045ab66f68b3e9fe9a",
    "tests/framework/edits/ReuseReset.lean":"8ab48990053f8ef7a3fbf476c9fb464ccce5a8a1d1a0b7ada7b4209681d98303",
    "tests/framework/edits/Shared.lean":"e575369f73332150e5d268343d3df94ec7457f9cb27144d6a216c287d064da62",
    "tests/framework/edits/SharedIdentity.lean":"fea01444330bb4ea30d70a60d40585fe7b1a516fb0cbf5151cdf878577b6e79c",
    "tests/framework/edits/SharedIdentityAudit.lean":"490894fdf218c91638499de5101fe1b4f43e304faf4b703a8167f500d389d7b6",
    "tests/framework/edits/Compare.lean":"653a8820823c45b08ac93c681f46d9852207d1949f05c219ce008b5d2b26639b",
    "tests/framework/edits/Rejection.lean":"a6c462350844634c4b5d00adfaf82362d4845f8a544ebe4ac3a47c9e6dc74051",
    "tests/framework/edits/Count.lean":"22a8d972492876c17e517f56fedb3e317ae7d2e5e5f2e2b19c6ed7140d850156",
    "tests/framework/edits/Reset.lean":"2b9f72902b7c3bdbb8ac01f907b0ea82f908a44631d1fe7db0f9a3481f82d360",
    "tests/framework/edits/Replace.lean":"83f7f2c1e9725c8d98926f8ca45206a8c19d6e6541d43bdb10d5c5a4b10c5a3a",
    "examples/deterministic/accumulation.hpp":"0ae56f1254d34e164125ab8d781bc2d2a50c9096cdfaac0492dbd74fb82acd16",
    "examples/deterministic/a/accumulator.hpp":"e81b2bb3a99f80898b6f981c96824d67d69d5b07a38fdfb93f49e804f58bba0a",
    "examples/deterministic/count.hpp":"1bafdb711a10434beba9c9e5ef3e3853578c100736223d62bb5015b7be8f71e9",
    "examples/deterministic/b/owner.hpp":"78a1ebd09602199dc6b2c5045993884c38623f592044f63d5ad471b573574ad6",
}


def edit(m):
    return l.read(PINS, EDIT+m+".lean")


def source(side, shared):
    unit, op = side.lower(), ("advance" if side=="A" else "destroy")
    extra = "import "+D+"\n" if shared else ""
    if shared:
        proof = chunk(edit("Shared"),"theorem source"+side+" :","\n\n")
    else:
        proof = (f"theorem source{side} : Binding.Holds Pair.{unit} {op}.call :=\n"
                 f"  ShiftTest.map{side}.source")
    return "import Shift\n"+extra+"""namespace ReadRole
open Theseus Theseus.Framework """+("Theseus.Framework.Dependencies" if shared else "")+"""
open ShiftTest (advance destroy aOriginal bOriginal)
"""+proof+"\nend ReadRole\n"+prints(["ReadRole.source"+side])


def map_sections(side, shared):
    text=edit("Shared")
    dst="BA" if side=="A" else "AB"
    link=chunk(text,"theorem to"+dst+" :","\n\n")
    if not shared:
        link=unique(link,"source"+side+".binding","source"+side)
    call=chunk(text,"theorem mapped"+side+" ","\n\n")
    return dict(header="""import RoleSource
import LinkedShift

noncomputable section
namespace ReadRole
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open ShiftTest (a b advance destroy)
open Iris Iris.BI
local bi (IProp CppGF)

""", bindingReads=link+"\n\n", transport=call+"\nend ReadRole\n",
        reports=prints(["ReadRole.to"+dst, "ReadRole.mapped"+side]))


def mapped(side,shared):
    op,dst=("advance","BA") if side=="A" else ("destroy","AB")
    blocked=["LinkedShift."+op,"LinkedShift.to"+dst,"Shared","Direct","ReadRole.source"+("B" if side=="A" else "A")]
    required=["ReadRole.source"+side,"ShiftTest.map"+side,"ReadRole.to"+dst,
              "Theseus.Framework.Transport.Shift.Checked.link","Transported."+op,
              "Theseus.Framework.Transport.method","Pair.Bindings.combined"+dst]
    if shared:
        required.extend([D+".declaration",F+"binding"])
    else:
        blocked.append(D)
    return ["ReadRole.mapped"+side,blocked,required]


def identity(site,shared):
    # Follow the actual argument from the mapped operation and/or the live
    # plan use, eliminating unused lets. Never infer identity from names alone.
    side=site[-1].upper()
    ismap=site.startswith("api")
    if not (shared or not ismap):
        return "", ""
    code=chunk(edit("SharedIdentityAudit"),"private def proof ","private def mapSource ")
    check=""
    if ismap or side=="B":
        op,arity=("advance",9) if side=="A" else ("destroy",6)
        check+=f"""  let selection ← argument ``ReadRole.mapped{side} ``Transported.{op} {arity}
  unless selection == ``ReadRole.to{'BA' if side=='A' else 'AB'} do throwError "wrong transport argument"
"""
        if shared:
            check+=f"""  unless (← argument selection ``{F}binding 1) == ``ReadRole.source{side} do
    throwError "wrong binding projection"
"""
    if not ismap:
        name=("Count" if side=="A" else "OwnerReset")+".Replay."
        heads=F+"matches" if shared else name+"roleReads"
        check+=f"""  unless (← argument ``{name}currentParent ``{R}Plan.Checked.use 2) == ``{heads} do
    throwError "wrong match supplier"
"""
        if shared:
            check+=f"""  let capture ← argument ``{name}currentParent ``{F}matches 1
  unless capture == ``{name}roleReads do throwError "wrong record"
"""
            if side=="B":
                check+=f"""  let retained ← argument capture ``{F}refresh 2
  unless retained == ``ReadRole.sourceB &&
      (← argument ``{name}currentParent ``{F}refresh 2) == retained do
    throwError "destructor mismatch across transport, current capture or application"
"""
        check+=f"""  let p ← getConstInfo ``{name}currentParent
  unless ← isDefEq p.type (mkConst ``{name}Expected) do throwError "changed parent judgment"
"""
    return code,check


def graph(folder,texts,deps):
    flat,native=deps
    nodes={}
    def visit(m):
        if m in nodes or m in texts or m.partition(".")[0] in b.catalog.EXTERNAL:
            return
        if m in native:
            base,path,imports="@translations",m+".lean",["Theseus.Declarations"]
        else:
            if m in flat:
                base=flat[m]
                path=str(Path(base)/(m+".lean"))
            else:
                need(m.startswith(("Theseus.","tests.framework.")),"unbound import "+m)
                base,path=b.catalog.source(m)
            imports=b.catalog.imports(m,path)
        local=not m.startswith("Theseus.") or m in (D,R.rstrip("."))
        nodes[m]=dict(base=base,path=path,imports=imports,compile=local)
        for dep in imports:
            visit(dep)
    for mod,code in texts.items():
        need(mod not in flat and mod not in native,"duplicate local module")
        for dep in re.findall(r"^import (\S+)$",code,re.M):
            visit(dep)
    case=b.graph(folder,texts,(nodes,native),AUDIT)
    need(not set("ReuseCount ReuseReset ReuseChecks Shared Direct SharedIdentity".split()) & set(case["graph"]),
         "imported assembled parent or earlier record proof")
    return case


class Roles(l.Reviewed):
    MEASURED, AUDIT = MEASURE, AUDIT
    ARMS = ["specialized","shared"]
    PINS,EMBEDDED=PINS,{}

    def support(self):
        flat,native=t.support()
        for mod in ("Compare","Count","Reset","Replace","Rejection"):
            same(flat.setdefault(mod,EDIT.rstrip("/")),EDIT.rstrip("/"),"flat binding")
        return flat,native

    def inputs(self,case,slot,texts):
        for name,path in [(t,t.SELF),(l,l.SELF),(sys.modules[__name__],SELF)]:
            same(str(Path(name.__file__).resolve()),str(ROOT/path),"record controller location")
        files=set(self.archives(slot["case"])) | set(t.pins()) | {SELF,t.SELF,l.SELF}
        files.update(s["path"] for s in case["graph"].values() if s["path"] in PINS)
        for path in files & PINS.keys():
            same(b.digest(ROOT/path),PINS[path],"reviewed source "+path)
        return files

    def design(self,folder,slot,deps):
        site,arm=slot["case"],slot["arm"]
        texts=self.body(site,arm)
        checks,types,groups=self.evidence(site,arm)
        body=l.audit(site,arm,list(texts),checks,types,groups)
        defs,checks=identity(site,arm=="shared")
        body=unique(body,"run_meta do",defs+"run_meta do")
        texts[AUDIT]=unique(body,"  let env ← getEnv\n","  let env ← getEnv\n"+checks)
        case=graph(folder,texts,deps)
        visible=b.links.restrict(MEASURE,case["graph"],case["native"])["graph"]
        same(D in visible,arm=="shared","record ablation")
        need({NEG,PEER,AUDIT}.isdisjoint(visible),"control in measured region")
        same(sorted(set(case["native"]) & {"EditA","EditB"}),
             ["EditA","EditB"] if site.startswith("edit") else [],"edited inputs")
        return texts,case

    def prices(self,case,slot,texts,raw):
        bill=super().prices(case,slot,texts,raw)
        if SOURCE in texts:
            bill["bindingProducer"]=dict(module=SOURCE,sha256=cov.digest(texts[SOURCE].encode()),
                                         stage="measured-support" if case["order"].index(SOURCE) <
                                             case["order"].index(MEASURE) else "cross-check",
                                         tokens=raw["generated"][SOURCE])
        return bill
