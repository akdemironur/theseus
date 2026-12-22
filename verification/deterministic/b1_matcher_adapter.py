"""One source projection of the real Pop/Assign interaction per public slot."""
import json
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_views as v
from b1_views import ROOT, BASE, p, n, same, need, digest, change, prints

SELF = BASE+"b1_matcher_adapter.py"
SITES = ["queue","unique"]
ARMS = ["direct","matcher","adapter","both"]
MEASURED, CONTROL, AUDIT = "InteractionMethod InteractionReject InteractionCheck".split()
m = p.replay.matching
PINS = {
    "tests/framework/views/MatchQueue.lean":"91603bb734d19b5b31195217a00986070c07bd2f5940b90c4c92b65141a68319",
    "tests/framework/views/MatchUnique.lean":"1b96efd6fc5ef788cb4002e664d3734fec1117fdebcf751795c68cc474f66add",
    "tests/framework/views/MatchAudit.lean":"64c11702d42d6792a326e9d850bb877210fdca7a610ac037577b13f296dd4629",
    "tests/framework/views/RefineQueue.lean":"1bac63bc51406071153222520bd29dc67e83d3dd010803398d9d61ece7edc620",
    "tests/framework/views/RefineUnique.lean":"aab447bcd70afe3056baa5a7cd3e49c324f8a803d1ead3315a922e30f304983c",
    "Theseus/Framework/Refinement.lean":"b4a2868c1c3b4dcba1995c205fec23759cf4bcdcae731ea80d6a1fa5c98e8d4e",
    "Theseus/Framework/ResourceLaws.lean":"ee662f1c32ec172d9c4df44633d32bae154d81bb8d31ef0469505f090f5b2252",
    "Theseus/Framework/SpatialPlan.lean":"6be616b08cad565ba2fb583ab4dabfed9c2c403fb02062a1e30d5f98973d67ce",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/invoke/Check.lean":"4622f7435258d33d016fbebfec9b18bbe9f444476be51f0ed50f557d296552d3",
    "verification/deterministic/development/matching.py":"5ad3fbe8b8fa9bb51d190317e1f16790ed298096ed0f688caa7b5620e6b7fa8d",
}
BITS = {"Queue":("byHand","planned"),"Unique":("gatherManual","gatherMatched")}


def code(mod,*spans):
    path = v.HERE+mod+".lean"
    data = (ROOT/path).read_bytes()
    same(n.cov.digest(data),PINS[path],"matcher-adapter origin "+mod)
    lines = data.decode().splitlines(True)
    need(all(1<=i<=j<=len(lines) for i,j in spans),"projection lines")
    return "".join("".join(lines[i-1:j]) for i,j in spans)


def mode(slot):
    site,arm = slot["case"],slot["arm"]
    need(site in SITES and arm in ARMS,"matcher-adapter selection")
    return site.title(),arm,arm in ("matcher","both"),arm in ("adapter","both")


def endpoints(slot):
    shape,arm,matched,_ = mode(slot)
    stem = m.PREFIX+shape+"."
    return dict(law=stem+BITS[shape][matched],operation=stem+arm,
                client=[stem+("call" if shape=="Queue" else "open")+s for s in m.CASES[shape]],
                link=[stem+arm+s for s in m.CASES[shape]])


def controls(slot):
    shape,*_ = mode(slot)
    stem = m.PREFIX+shape+"."
    return {"proof:missing-permission":stem+"missingPermission","selection:wrong-adapter":stem+"wrongAdapter"}


def reports_for(slot):
    """Filter the independent interaction receipt, retaining its ordering and axiom sets."""
    shape,arm,matched,_ = mode(slot)
    before,clients = m.METHODS[shape]
    keep = [x for x in before.split() if x!=BITS[shape][not matched]]
    keep += [arm,"other","install",*clients.split(),*(arm+x for x in m.CASES[shape])]
    wanted = [*keep,"wrongAdapter","missingPermission"]
    ax = [line for line in m.axioms(shape) if line.split("'")[1].split(".")[-1] in wanted]
    same([s.split("'")[1] for s in ax],[m.PREFIX+shape+"."+x for x in wanted],"interaction report order")
    return keep,ax[:-2],ax[-2:]


def spans(slot):
    shape,arm,matched,_ = mode(slot)
    i = ARMS.index(arm)
    if shape=="Queue":
        return [(1,25),(32,36) if matched else (26,31),(37,120),(121+i,121+i),
                (125,154),(155+2*i,156+2*i)]
    return [(1,60),(69,74) if matched else (61,68),(75,99),
            [(100,100),(101,101),(102,103),(104,105)][i],(106,142),(143+2*i,144+2*i)]


def application(slot):
    shape,*_ = mode(slot)
    pieces = [code("Match"+shape,r) for r in spans(slot)]
    return "\n".join(pieces)+"\n"+prints(reports_for(slot)[0])+"end "+m.PREFIX+shape+"\n"


def review(slot):
    shape,_,matched,_ = mode(slot)
    if shape=="Queue":
        source = code("MatchQueue",(10,13),(164,188))
        if not matched:
            # Keep the positive reference to the selected extraction at the
            # identical type. The failing matcher probe itself stays enabled.
            source = change(source,("⟨planned γ s g q a h old,","⟨byHand γ s g q a h old,"))
    else:
        source = code("MatchUnique",(9,12),(152,188))
    return ("import "+MEASURED+"\n\n"+source+prints(["wrongAdapter","missingPermission"])+
            "end "+m.PREFIX+shape+"\n")


def expected(slot):
    shape,arm,_,_ = mode(slot)
    i = ARMS.index(arm)
    base = 20 if shape=="Queue" else 35
    return code("MatchAudit",(11,11) if shape=="Queue" else (12,12),
                (13,16) if shape=="Queue" else (17,18),
                *((base+j+i,base+j+i) for j in (0,5,10)))


def audit(slot):
    shape,arm,matched,_ = mode(slot)
    queue = shape=="Queue"
    reject = code("MatchAudit",(50,52) if queue else (54,56)).replace(".both","."+arm)
    # Build sibling names as blocked names. Only one of the four may be
    # resolved in this module. The absent matcher theorem is quoted raw.
    body = code("MatchAudit",(58,83),(84,97) if queue else (99,112))
    absent = "Match"+shape+"."+BITS[shape][not matched]
    body = change(body,("for arm in arms do","for arm in ([`"+arm+"] : List Name) do"),
                  ("``"+absent,"`Theseus.Tests."+absent))
    forbidden = "Queue.pop_spec" if queue else "Unique.assign_spec"
    return ("import "+CONTROL+"\nimport tests.framework.invoke.Check\n\n"+code("MatchAudit",(8,10))+
            expected(slot)+"\n"+reject+"\n"+body+f"""

run_meta do
  let env ← getEnv
  checkModules env [`{MEASURED}] [``{forbidden}] {v.names(endpoints(slot)["link"])}
  checkModules env [`{CONTROL}] [``{forbidden}] {v.names(controls(slot).values())}
  logInfo "checked matcher-adapter {shape} {arm}"

end Theseus.Tests.MatchAudit
""")


def expected_trace(shape):
    return json.dumps(m.recipe(shape),sort_keys=True,ensure_ascii=False,separators=(",",":"))


def audit_lines(slot):
    shape,arm,*_ = mode(slot)
    contract = ["matched "+v.TEST+s for s in re.findall(r"^#cpp_expect (\S+)",expected(slot),re.M)]
    same(len(contract),6,"provider, clients, method, links")
    return contract+[f"checked matcher-adapter {shape} {arm}"]


class Interaction(p.Adapter):
    ROW = "matcher-adapter"
    POLICY = "5780a177bdd84410d0fc849f4ef9edb4e91232132087498bd1f5ffa841d43f67"
    SELF,SITES,ARMS,MEASURED,AUDIT = SELF,SITES,ARMS,MEASURED,AUDIT
    endpoints = staticmethod(endpoints)
    controls = staticmethod(controls)

    def support(self):
        same(list(m.ARMS),ARMS,"interaction receipt policy")
        same(str(Path(v.__file__).resolve()),str(Path(__file__).resolve().with_name("b1_views.py")),"view helper")
        for path,pin in PINS.items():
            same(digest(ROOT/path),pin,"reviewed source "+path)
        return p.support("matching")

    def design(self,folder,slot,deps):
        texts = {MEASURED:application(slot),CONTROL:review(slot),AUDIT:audit(slot)}
        case = p.graph(folder,texts,deps,AUDIT)
        active = v.check_spine(case,slot,MEASURED,{"MatchQueue","MatchUnique","MatchAudit",CONTROL,AUDIT})
        shape,arm,matched,adapted = mode(slot)
        same(sorted({"RefineQueue","RefineUnique"}&active),["Refine"+shape],"crossed adapter")
        src = texts[MEASURED]
        same(src.count("set_option theseus.traceSpatial true in"),int(matched),"planner mode")
        same(src.count("RefineQueue.popRule" if shape=="Queue" else "RefineUnique.transferRule"),
             int(adapted),"adapter bit")
        same(re.findall(r"^theorem (direct|matcher|adapter|both)([ABC]?) ",src,re.M),
             [(arm,s) for s in ["",*m.CASES[shape]]],"projected choices")
        return texts,case

    def inputs(self,case,slot,texts):
        return {v.SELF,*PINS}|v.sources_for(case)

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"compilation scope")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        shape,arm,matched,adapted = mode(slot)
        _,positive,negative = reports_for(slot)
        lines = logs[MEASURED].splitlines()
        same(lines,([expected_trace(shape)] if matched else [])+positive,"exact recipe and positive reports")
        same(logs[CONTROL].splitlines(),negative,"diagnostic proofs")
        same(logs[AUDIT].splitlines(),audit_lines(slot),"typed interaction audit")
        return dict(matcher=matched,adapter=adapted,trace=m.recipe(shape) if matched else None,
                    operation=endpoints(slot)["operation"],positive=positive,negative=negative,checks=audit_lines(slot))

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,v.sources_for(case))
        shape,_,matched,adapted = mode(slot)
        pieces = [code("Match"+shape,r) for r in spans(slot)]
        pieces.append(prints(reports_for(slot)[0])+"end "+m.PREFIX+shape+"\n")
        parts = dict(zip(["header","extraction","bodyOrAssembly","operation","installation","links","reports"],
                         [n.lex(s,".lean") for s in pieces],strict=True))
        same(sum(parts.values()),bill["tokens"]["application"],"interaction decomposition")
        bill["applicationSplit"] = parts
        bill["evidence"] = {"spatial-recipes":[m.recipe(shape)] if matched else [],
                            "public-adapters":[v.TEST+"Refine"+shape+(".popRule" if shape=="Queue" else ".transferRule")]
                            if adapted else []}
        return bill


runner = Interaction()
project,sources = runner.project,runner.sources
bind,approved = runner.bind,runner.approved
produce,check = runner.produce,runner.check
