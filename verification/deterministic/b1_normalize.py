"""Public phase 6 treatment and fixed controls. One original proof per comparison."""
from pathlib import Path
import json
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_projection as p
from b1_projection import ROOT, BASE, same, need, digest, n, fields, intval
from b1_cleanup import names, prints, read_prints, substitute

SELF = BASE+"b1_normalize.py"
PLAN = "tests/framework/plan/"
MEASURED, REJECT, AUDIT = "NormalizeInput NormalizeReject NormalizeCheck".split()
SITES = ["borrow","scan"]
ARMS = ["reduction","validated-sharing","staged-normalization"]
NS = "Theseus.Tests.Normalization."
BORROW = NS+"Borrow."
SCAN = "NormalizeScan."
ENGINE = "Theseus.Framework.Normalize."
STAGE = ENGINE+"Measure."
SEARCH = "Theseus.Library.Search.Library"
FILES = ["examples/library/search.hpp","examples/library/search_selection.cpp"]

PINS = {
    "lean-toolchain":"8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "Theseus/Framework/Normalize.lean":"8137b47e5bfe7803496e518e235c10f1a18b8a5d0176114c192af69a3618b931",
    "Theseus/Framework/NormalizeMeasure.lean":"17ab05e52ac00317661186b75776334fb2a7f75445bc1af1ca9e4e3bfc8ad6de",
    "Theseus/Framework/Integral.lean":"2d21feaaba40571feb885d6f93a9e6cc61f34dde7b13db9ba456d0483af631b5",
    "Theseus/Framework/WhileMode.lean":"42259bf3564ac53cf69888e51f9f0a6311fd65a8f95f4815f6b908eda66fff80",
    "Theseus/Framework/SpatialMode.lean":"babc6544cee5078439fec9dcb62fb44d8c2ab29e0ac3576dab78a135d9ae3038",
    "Theseus/Logic/Slice.lean":"71467827ac6d72c917450051ab9c64fb08592d8a96382f0a93bb647d94e859f9",
    "Theseus/Library/Padding.lean":"5e1e48141d8068a2ae5d759898d8e994c68cdeedab8cf02879627fa1d686b397",
    "Theseus/Inputs/Search.lean":"12575413c26b992e09e0f070f5aa7f269c9d1da277e77071c48fb9c989d6bf63",
    "Theseus/Library/Search/Library.lean":"747a3b39dcbaadd634f4fce8bbd4ab0fd8153d402d808f7478fb4371373745c1",
    "Theseus/Applications/Seek/Selected.lean":"4d78a0db6d5365c6f9efae30228db8b1e28e4fc0dae1dcebd912de49cc085c4a",
    "Theseus/Applications/Seek/Traversal.lean":"9f466255cd5fb0da293dc5804f41a37b87fd350ff4bda96896934265f5444257",
    "tests/framework/plan/NormalizeBorrow.lean":"d229bf68aa747c1ef8c22ea834e3b36a69545526dab863fe87376c5040cc47de",
    "tests/framework/plan/NormalizeScan.lean":"3efc00bca5444b23ae90801f5a4a70008321b3902d46b5037657f1120a0a32e5",
    "tests/framework/plan/NormalizeControls.lean":"031a81cf54325e5f63d71dfd7052b000d92050d1c2417314cbd5296458cf0168",
    "tests/framework/plan/NormalizeAudit.lean":"7dd50a14d0c983bbb3b9187d23e6d8782fa6087d9306412e2455554f29874d26",
    "tests/framework/plan/NormalizeClosure.lean":"7d93af453cf693b54130df940ca37f8af18b4accdfd2cd1cd11dc0a1ddec64fc",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/invoke/Check.lean":"4622f7435258d33d016fbebfec9b18bbe9f444476be51f0ed50f557d296552d3",
    "verification/deterministic/b1_cleanup.py":"0c951d8a8c5c2f8ce193b10633c92a866f6f3e634e3b01b254343adbe671f837",
}


def reviewed(pins):
    for path,pin in pins.items():
        same(digest(ROOT/path),pin,"reviewed input "+path)
    same((ROOT/"lean-toolchain").read_text().strip(),"leanprover/lean4:v4.37.1","compiler interface")


def extract(pins,unit,*spans):
    path = PLAN+unit+".lean"
    data = (ROOT/path).read_bytes()
    same(n.cov.digest(data),pins[path],"projected template "+path)
    rows = data.decode().splitlines(True)
    need(all(1<=a<=b<=len(rows) for a,b in spans),"outside template "+path)
    return "".join("".join(rows[a-1:b]) for a,b in spans)


def native_files(case,units):
    paths = set()
    for name in units.keys() & case["graph"].keys():
        source = ROOT/case["graph"][name]["path"]
        rows = [s for s in source.read_text().splitlines() if s.startswith("-- ") and
                " SHA256 " in s and not s.startswith("-- Declarations ")]
        same(rows,["-- "+k+" SHA256 "+digest(ROOT/k) for k in units[name]],"translation "+name)
        paths.update(units[name])
    return paths


def counter(line,name,sharing):
    # Native Normalize.wrap output. Keep the helper and parent separate.
    head,sep,data = line.partition(" sharing="+str(sharing).lower()+" ")
    same(head,"normalize some ("+name+")","normalization origin")
    need(sep,"normalization mode")
    def unique(pairs):
        need(len(dict(pairs))==len(pairs),"duplicate normalization counter")
        return dict(pairs)
    c = json.loads(data,object_pairs_hook=unique)
    fields(c,"visited depth binders scopes eligible distinct hits reused mismatches")
    for value in c.values():
        intval(value)
    need(0<c["depth"]<=2048 and 0<=c["binders"]<c["depth"]<=c["visited"]<=250000,
         "traversal bounds")
    need(c["binders"]<c["scopes"]<=c["visited"] and
         c["visited"]>=c["eligible"]==c["distinct"]+c["hits"] and
         c["distinct"]>=min(1,c["eligible"]) and
         c["mismatches"]<=c["eligible"]*(c["eligible"]-1)//2, "scope accounting")
    same(c["reused"],c["hits"] if sharing else 0,"normalization hits")
    return c


def observations(log,counts,roots):
    lines = log.splitlines()
    measured = {name:counter(line,name,mode) for (name,mode),line in
                zip(counts,lines[:len(counts)],strict=True)}
    same(len(measured),len(counts),"repeated declaration")
    return dict(counts=measured,axioms=read_prints("\n".join(lines[len(counts):]),roots))


def choice(s):
    need(s["case"] in SITES and s["arm"] in ARMS,"normalization selection")
    i = ARMS.index(s["arm"])
    return s["case"]=="borrow",i


def endpoints(s):
    borrow,i = choice(s)
    if borrow:
        active = BORROW+("reduction","shared","staged")[i]
        return dict(normalization=active,plan=BORROW+"Adjacent",
                    operation=[BORROW+x for x in ("prefixStore","restoreRange","lendRange","restoreUpdated")])
    return dict(normalization=SCAN+("directStep","sharedStep","stagedStep")[i],
                plan=SCAN+"search",operation=[SCAN+("reduction","scan","staged")[i]])


def controls(s):
    choice(s)
    return {key:REJECT+"#"+key for key in
            ("replay:binder-change","replay:metavariable-change","replay:corrupted-cast")}


def parts(s):
    borrow,i = choice(s)
    ep = endpoints(s)
    law = ep["normalization"].split(".")[-1]
    if borrow:
        def read(*spans):
            return extract(PINS,"NormalizeBorrow",*spans)
        use = read((66,91))
        same(use.count("staged"),4,"all adjacent uses")
        return [("context",read((1,31))),
                ("normalization",read(((32,41),(42,51),(52,65))[i])),
                ("operation",use.replace("staged",law))]
    def read(*spans):
        return extract(PINS,"NormalizeScan",*spans)
    return [("context",read((1,53))),("normalization",read(((54,61),(62,69),(70,87))[i])),
            ("plan",read((88,160))),("operation",read((161+9*i,169+9*i),(188,188)))]


def positive(s):
    ep = endpoints(s)
    return "".join(text for _,text in parts(s))+"\n"+prints([ep["normalization"],*ep["operation"]])


def refusal(s):
    # Keep both run_meta blocks verbatim. Mark only checked returns, after restore.
    source = extract(PINS,"NormalizeControls",(1,82))
    first,second,third = controls(s)
    at = lambda i:extract(PINS,"NormalizeControls",(i,i))
    source = substitute(source,(at(50),at(50)+f'  logInfo "{first}"\n  logInfo "{second}"\n'),
                        (at(80),at(80)+f'  logInfo "{third}"\n'))
    return "import "+MEASURED+"\n"+source+"\n"+prints([NS+"bound",NS+"recoverAfterChildren",STAGE+"sound"])


def targets(s):
    borrow,_ = choice(s)
    ep = endpoints(s)
    if borrow:
        context = """open Theseus Logic Logic.Indexed Tests.Normalization.Borrow Iris Iris.BI
local bi (IProp CppGF)"""
        sig = "∀ {γ : GName} {a : Addr} {g : Nat} {xs ys : List Int} {F : Assertion}, Adjacent γ a g xs ys F"
        return context,{ep["normalization"]:sig,
            BORROW+"restoreUpdated":"""∀ {γ : GName} {a : Addr} {g k : Nat} {y : Int} {xs ys : List Int} {F : Assertion},
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g (xs.set k y) ⊢
      F ∗ slice γ a g (xs.set k y ++ ys)"""}
    context = """open Theseus Framework Framework.VC Logic Logic.Indexed Library Library.Search
open Applications.Seek Applications.Seek.Operations NormalizeScan"""
    args = "∀ {w : Window D} {m : Memory} {F : Nat → Memory}"
    ops = "Operations library w locs .object m F"
    return context,{ep["normalization"]:args+", "+ops+" → NormalizeScan.Step m F",
                    ep["operation"][0]:args+" {k : Code} {vs : Stack} {xs : List Int}, "+ops+""" →
    Suffix w m w.first xs → m.blocks.size + Mode.room .object xs.length ≤ 2^31 →
    Object.Ordinary k → Traversal library site.statement (F w.first) k vs
      (answer w.key (w.first,xs)) (tests w.key xs) (fun a _ => Suffix w m a.1 a.2) (release w m F)"""}


def expect(context,types):
    return "section\n"+context+"\n"+ "".join("#cpp_expect "+k+" : "+v+"\n" for k,v in types.items())+"end\n\n"


def markers(s):
    return ["matched "+k for k in targets(s)[1]]+["checked normalize "+s["case"]+" "+s["arm"]]


def audit(s):
    borrow,i = choice(s)
    active = endpoints(s)
    primary = active["normalization"]
    roots = active["operation"]
    disabled = []
    for arm in ARMS:
        sibling = endpoints(dict(s,arm=arm))
        if sibling!=active:
            disabled.append(sibling["normalization"])
            if not borrow:
                disabled += sibling["operation"]
    disabled += ["Theseus.Applications.Spatial","WhileSearch","Theseus.Applications.Seek.Operations.traverse",
                 "Theseus.Applications.Seek.implementationAt","Theseus.Applications.Seek.genericAt"]
    if i!=2:
        disabled += [STAGE+"sound"]
    need_laws = ([f"Theseus.Logic.Indexed.slice.{law}" for law in ("focus","join","split")] if borrow else
                 [SCAN+"site",SCAN+"search",SCAN+"release","Theseus.Framework.VC.Plan.run"]+
                 ["Theseus.Applications.Seek.Operations."+law for law in ("inspect","increment","leave","stop")])
    if i==2:
        need_laws += [STAGE+"sound"]+([] if borrow else [STAGE+"prior",STAGE+"bound"])
    return """import NormalizeReject
import tests.framework.invoke.Check

"""+expect(*targets(s))+f"""namespace Theseus.Tests.Normalization
open Lean Framework.Normalize

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let engine := [``prepare,``validate]
  let blocked := {names(disabled,"`")} ++ engine
  let active := {names(roots)}
  checkModules env [`NormalizeInput] blocked ({names(need_laws)} ++ active ++ [``{primary}])
  for root in active do checkPass env [root] blocked [``{primary}]
  checkPass env active blocked {names(need_laws)}
  checkModules env [`NormalizeReject,`Theseus.Framework.NormalizeMeasure] engine
    [``bound,``recoverAfterChildren,``Measure.sound]
  checkModules env [`Theseus.Framework.Normalize] [] engine
  logInfo "{markers(s)[-1]}"

end Theseus.Tests.Normalization
"""


def charge(bill,items):
    parts = {}
    for label,text in items:
        parts[label] = parts.get(label,0)+n.lex(text,".lean")
    bill["applicationSplit"] = parts
    same(sum(parts.values()),bill["tokens"]["application"],"projected source partition")


class Normalize(p.Adapter):
    ROW = "normalize"
    POLICY = "ca92736cb176e7fa43c69653d6960cb1e8112e0950758795255f7fb5f7b77e06"
    SELF,SITES,ARMS,MEASURED,AUDIT = SELF,SITES,ARMS,MEASURED,AUDIT
    endpoints,controls = staticmethod(endpoints),staticmethod(controls)

    def support(self):
        reviewed(PINS)
        return p.support("normalize","matching")

    def design(self,folder,slot,deps):
        texts = {MEASURED:positive(slot),REJECT:refusal(slot),AUDIT:audit(slot)}
        case = p.graph(folder,texts,deps,AUDIT)
        graph,order = case["graph"],case["order"]
        need(not case["native"] and not any(m.startswith("tests.framework.plan.Normalize") for m in graph),
             "prior normalization proof")
        first = p.links.restrict(MEASURED,graph,{})
        same(order[:len(first["order"])],first["order"],"early normalization controls")
        same(SEARCH in first["graph"],slot["case"]=="scan","search selection")
        same(sorted(first["graph"].keys()&texts.keys()),[MEASURED],"open input")
        ep = endpoints(slot)
        share = slot["arm"]!="reduction"
        expected = 1 if slot["case"]=="borrow" else 2
        same(re.findall(r"cpp_(share|count)_terms =>",texts[MEASURED]),
             ["share" if share else "count"]*expected,"normalization treatment")
        candidates = "reduction shared staged directStep sharedStep stagedStep scan".split()
        actual = re.findall(r"^theorem ("+"|".join(candidates)+r") ",texts[MEASURED],re.M)
        wanted = [ep["normalization"]]+([] if slot["case"]=="borrow" else ep["operation"])
        same(actual,[k.split(".")[-1] for k in wanted],"crossed normalization")
        same(any(t in texts[MEASURED] for t in ("Measure.sound","Measure.bound","Measure.prior")),
             slot["arm"]=="staged-normalization","wrong measure stage")
        return texts,case

    def inputs(self,case,slot,texts):
        return set(PINS)|native_files(case,{SEARCH:FILES})

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"normalization build order")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        ep = endpoints(slot)
        borrow,i = choice(slot)
        selected = [ep["normalization"],*ep["operation"]]
        measured = selected[:1] if borrow else selected
        result = observations(logs[MEASURED],[(k,i!=0) for k in measured],selected)
        need(all(c["hits"]>0 for c in result["counts"].values()),"no repeated keys")
        rows = logs[REJECT].splitlines()
        need(len(rows)>=5,"normalization control log")
        same([rows[1],rows[2],rows[4]],list(controls(slot)),"normalization refusals")
        probe = observations("\n".join([rows[0],rows[3],*rows[5:]]),
                             [(NS+"bound",True),(NS+"recoverAfterChildren",True)],
                             [NS+"bound",NS+"recoverAfterChildren",STAGE+"sound"])
        same(logs[AUDIT].splitlines(),markers(slot),"normalization targets and audit")
        return dict(measured=result,controls=probe,checks=markers(slot),types=targets(slot)[1])

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,native_files(case,{SEARCH:FILES}))
        ep = endpoints(slot)
        charge(bill,[*parts(slot),("reports",prints([ep["normalization"],*ep["operation"]]))])
        laws = ([STAGE+"sound"]+([] if slot["case"]=="borrow" else [STAGE+"bound",STAGE+"prior"])
                if slot["arm"]=="staged-normalization" else
                ["List.length_set","List.length_append"] if slot["case"]=="borrow" else
                ["Theseus.Library.Method.padded_size","Theseus.Logic.Object.holes_at"])
        bill["evidence"] = {"binder-keys":"Theseus/Framework/Normalize.lean","projection-laws":laws,
                            "normalized-terms":[ep["normalization"]]+([] if slot["case"]=="borrow" else ep["operation"])}
        return bill


runner = Normalize()
project,sources = runner.project,runner.sources
bind,approved = runner.bind,runner.approved
produce,check = runner.produce,runner.check
