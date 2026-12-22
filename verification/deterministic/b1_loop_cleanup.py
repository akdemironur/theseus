"""Public Mini/partial comparisons, projected from the checked two-by-two applications."""
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_cleanup as life
import b1_projection as p
from b1_projection import ROOT, BASE, n, need, same, digest
from b1_cleanup import GR, IC, MINI, names, prints, read_prints, substitute

SELF = BASE+"b1_loop_cleanup.py"
SITES = ["growth","partial"]
ARMS = ["direct","inferred-loop","composed-cleanup","both"]
OPS = ["direct","inferredLoop","composedCleanup","both"]
MEASURED, REVIEW, AUDIT = "LoopInput LoopReview LoopAudit".split()
PI = "Theseus.Tests.Interaction."
GL, GC, GE = [GR+"Interaction"+suffix+"." for suffix in ("Loop","Client","Link")]
PROGRAM = "tests.framework.partial.Library"
HEADER = "tests/framework/partial/list.hpp"
SOURCE = {
    "loop":"lifetime/InteractionLoop", "cleanup":"lifetime/InteractionCleanup",
    "fill":"lifetime/InteractionCleanupFill", "run":"lifetime/InteractionCleanupRun",
    "client":"lifetime/InteractionClient","link":"lifetime/InteractionLink",
    "audit":"lifetime/InteractionAudit","finish":"partial/InteractionCleanup",
    "body":"partial/Interaction","controls":"partial/InteractionAudit",
}

PINS = {
    "tests/framework/lifetime/InteractionLoop.lean":"d2b083c45b7826005efaa13318ff6c09f822d6eaddbe5258ec5cfa651107df51",
    "tests/framework/lifetime/InteractionCleanup.lean":"8463b405adc092fd27737a169be063dade2c1820c7769978cc90d52523f0efff",
    "tests/framework/lifetime/InteractionCleanupFill.lean":"8f765919d328412497174a82bce8fcee4cd9d42cec992b2cf8abac28fa2b5ffa",
    "tests/framework/lifetime/InteractionCleanupRun.lean":"084c6b4a5910ec4d36e11d3c386ec47d3bbff0b952dc3bf92d339dbf5e145e43",
    "tests/framework/lifetime/InteractionClient.lean":"cf4afc69beef610d28128d8edcd7b44f66df0c8e4d17d884ba35d8446376f4cd",
    "tests/framework/lifetime/InteractionLink.lean":"ca3b03c329c94a30e3c66568d993141a890a856bb8b67956fa4fea3afb3747a2",
    "tests/framework/lifetime/InteractionAudit.lean":"5ab543c6dd35832fd777c890261f76b764ea845c334728bd8e672afdd282f4c7",
    "tests/framework/partial/InteractionCleanup.lean":"516f9a60b30491175baaf30b8ab7f0eaf908ede83c9c19146c9802b18310b5c7",
    "tests/framework/partial/Interaction.lean":"162cc14ce578cf69c2afdcff1f0cd7fc37aacc5676477b8a784b850a32a94ac2",
    "tests/framework/partial/InteractionAudit.lean":"889ffd4d9cd2bc5e5148963033f51cc5eb1fd507e58e3f16a3c768bd7cd23528",
    "tests/framework/partial/Library.lean":"9d3cece466eac635b86ab70d1f8a673eabcb9dc0b267e5dcf71f76d503e65a31",
    "tests/framework/partial/Manual.lean":"dca3429379728d42fef8085744a310a043f082445fe0d999f4788919a33582ea",
    "tests/framework/partial/Separate.lean":"8c2f48b1a6a33924c781838ea5be6ab1b2fd41f2dfb9ba2d42c60c35185d37c7",
    "tests/framework/partial/Controls.lean":"b1001cbba9721f313a7fd82bc8dada9f8f4f59d3c19780d18b5e5295b85f6f7f",
    "tests/framework/lifetime/GrowthProvider.lean":"4db195febc337106a60698cc645544edbafea108825e8ebb0b371d5164b544d0",
    "tests/framework/lifetime/GrowthClient.lean":"f177759876cd8402b695a2db13693b8d93701d451dc49d6678b255942e471867",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
    "tests/framework/invoke/Check.lean":"4622f7435258d33d016fbebfec9b18bbe9f444476be51f0ed50f557d296552d3",
    "Theseus/Framework/SeparateLoop.lean":"2797c631af33090043b8c164d64a8a52a6f628c88004488fcbe85539a3924226",
    "Theseus/Framework/JointLoop.lean":"1777eb5fb9469c445359553530b2a55a75b0f5d3e480b26f48360738e487ad28",
    "Theseus/Framework/LifetimeGrowth.lean":"c2fabfd288fae60e692943c7d3486c318ed37ef6095446dc16e98e372f4297c2",
    "Theseus/Library/Mini/Witness.lean":"5d213a7346401f31cc03d3643d93602523913c3daba422ba2589c583f0f8716d",
    "verification/deterministic/b1_cleanup.py":"0dcab4b816f82c0971362af1b738a3bc81dbd22ad1d3657f110d284f73000671",
}


def piece(path,pins,*ranges):
    data = (ROOT/path).read_bytes()
    same(n.cov.digest(data),pins[path],"source for "+path)
    lines = data.decode().splitlines(True)
    need(all(1<=a<=b<=len(lines) for a,b in ranges),"projection limits")
    return "".join("".join(lines[a-1:b]) for a,b in ranges)


def code(label,*ranges):
    return piece("tests/framework/"+SOURCE[label]+".lean",PINS,*ranges)


def selection(slot):
    need(slot["case"] in SITES and slot["arm"] in ARMS,"interaction selection")
    i = ARMS.index(slot["arm"])
    return slot["case"],i,OPS[i],bool(i%2),i>=2


def endpoints(slot):
    site,_,op,joint,cuts = selection(slot)
    if site=="growth":
        return dict(traversal=GL+("inferred" if joint else "explicit"),
                    cleanup=IC+("composed" if cuts else "manual"),operation=IC+op,link=[GE+op+"Verified"])
    family = PI+op[0].upper()+op[1:]+"."
    return dict(traversal=PI+("derivedLoop" if joint else "explicitLoop"),
                cleanup=PI+("Composed" if cuts else "Hand")+".finish",operation=PI+op,
                link=[family+s for s in ("partialCase","completeCase","emptyCase")])


def controls(slot):
    if selection(slot)[0]=="growth":
        # Both judgments are projections of a single refusal proof at this endpoint.
        return {"proof:lost-action":IC+"shortfall","proof:unpaid-cost":IC+"shortfall"}
    return {"proof:lost-action":PI+"lostAction","proof:unpaid-cost":PI+"unpaid"}


def proof_names(slot):
    site,_,op,_,_ = selection(slot)
    e = endpoints(slot)
    proof = [e["traversal"],e["cleanup"],e["operation"],*e["link"]]
    if site=="growth":
        proof += [IC+x for x in ("unwind","recover","refuseLast","fill","run","spec",op+"Spec")]
        proof += [GC+x for x in ("wrapper","push","reserve","release","factory","install","complete")]
        proof += [GE+op]
    else:
        proof += [PI+x for x in ("execute","invoke","whole")]
    return proof


def review_names(slot):
    site,_,op,_,_ = selection(slot)
    if site=="growth":
        return [IC+"reject",IC+"shortfall",GE+op+"Answer"]
    return [PI+x for x in ("callerActions","lostAction","missingLeave","missingCell","unpaid")]


def growth(i,joint,cuts):
    t = code("loop",(35,135) if joint else (31,33))
    if joint:
        # GrowthActive has a different local 'enter'. Keep the old binding.
        t = substitute(t,("((enter link old","((Applications.Rebuild.enter link old"))
    r = code("cleanup",(50,54) if cuts else (33,48))
    return [
        ("context",code("loop",(1,2))+"import GrowthClient\nimport GrowthProvider\n"+code("loop",(10,30))),
        ("loop-adapters",t),
        ("context",code("loop",(145,145))+code("cleanup",(6,32))),
        ("cleanup-adapters",r),
        ("continuations",code("cleanup",(56,112),(116,116))+"end\n"+code("fill",(7,141),(145,145))
            +code("run",(7,38))),
        ("assembly",code("run",(39+3*i,40+3*i),(51,60),(61+2*i,62+2*i),(113,113))+"end\n"),
        ("consumer",code("client",(9,66),(74,74))+
            code("link",(7,9),(10+3*i,11+3*i),(22+2*i,23+2*i),(39,39)))]


def partial(i,joint,cuts):
    return [
        ("context",code("finish",(1,3))+code("body",(2,2))+code("finish",(9,38))),
        ("cleanup-adapters",code("finish",(101,241) if cuts else (39,99))),
        ("context",code("finish",(249,249))+"end\n"+code("body",(7,18))),
        ("loop-adapters",code("body",(23,27) if joint else (19,22))),
        ("continuations",code("body",(28,71))),
        ("assembly",code("body",(72+i,72+i))),
        ("consumer",code("body",(77,94),(95+9*i,102+9*i),(148,148)))]


def pieces(slot):
    site,i,_,joint,cuts = selection(slot)
    items = (growth if site=="growth" else partial)(i,joint,cuts)
    if site=="growth":
        # Keep the Rebuild proofs unambiguous when GrowthProvider also imports
        # the Mini implementation. Only use Grow's public model here.
        names = "Library.Mini\nopen Mini.Grow (arg count count_max count_le desired Input completed_once)\nopen "
        items = [(label,part.replace("Library.Mini Mini.Grow ",names)
                            .replace("raised,install","raised,Dynamic.install")) for label,part in items]
    return items+[("reports",prints(proof_names(slot)))]


def application(slot):
    return "\n".join(part for _,part in pieces(slot))


def review(slot):
    site,i,op,_,cuts = selection(slot)
    out = "import LoopInput\n"
    if site=="growth":
        out += "import Theseus.Library.Mini.Witness\n"+code("run",(7,11),(70,100))
        out = substitute(out, ("len ▸ enough bill","len ▸ Applications.Rebuild.enough bill"))
        # Tie the omitted and underpaid conclusions directly to this operation.
        out += substitute(code("run",(73,74)),("theorem reject","theorem shortfall"))
        out += """    (link : Header.Linked library p) (old : Ready m s q) (credits : PlanAt m q.plan b)
    (legal : b.Legal) (reserved : m.blocks[0]? = some none)
    (source : Grow.Input Tracked.Members m s q last) (pos : 0 < n) (bound : n ≤ limit)
    (cap : count q last ≤ n) (actual : gather order stack = ([.ptr s.loc,.num n,.ptr (Grow.arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31)
"""
        out += code("run",(76,86))+f"""  exact reject
    ({op} link (i:=i) old credits legal reserved source pos bound cap actual ordinary safe room)
    funded short

end GrowthReplay.InteractionCleanup
end

"""
        out += substitute(code("audit",(8,9),(11+3*i,12+3*i),(83,83)),
                          ("open Lean Theseus Tests","open Theseus"))
    else:
        out += code("controls",(2,2))
        if not cuts:
            # Both checks need the actual temporary slot. Expose just this lemma here.
            out += code("finish",(9,20),(101,102),(111,120),(241,241),(249,249))+"end\n"
        out += code("controls",(8,70),(130,130))
    return out+"\n"+prints(review_names(slot))


def targets(slot):
    e = endpoints(slot)
    site,_,op,_,_ = selection(slot)
    if site=="growth":
        call = "∀ {p : Program}, Header.Linked library p → "
        return {e["traversal"]:call+"InteractionLoop.CopyPrefix p",
                e["cleanup"]:call+"InteractionCleanup.Retire p",
                e["operation"]:call+"InteractionCleanup.Operation p",
                IC+op+"Spec":"Grow.Spec program concrete concretePlan Tracked.Members",
                GE+op:"Caller.Complete program 42",
                GE+op+"Verified":"Logic.VerifiedMain program (· = 42) (fun _ => False)"}
    return {e["traversal"]:"Loop",e["cleanup"]:"Closing",e["operation"]:"Separate.Partial.Target",
            **{name:"∀ γ, Whole γ "+x for name,x in zip(e["link"],
                ["(populated 7) input 7 6 [z]","(populated 9) input 9 8 []","vacant [] 7 2 []"],strict=True)}}


def checks(slot):
    return "".join("#cpp_expect "+k+" : "+v+"\n" for k,v in targets(slot).items())


def markers(slot):
    return ["matched "+k for k in targets(slot)]+["checked loop-cleanup "+slot["case"]+" "+slot["arm"]]


def growth_audit(slot):
    _,_,op,joint,cuts = selection(slot)
    lists = code("audit",(39,44))
    absent = (["InteractionLoop.explicit"] if joint else
              ["InteractionLoop.inferredLoop","InteractionLoop.inferred","InteractionLoop.traverse","InteractionLoop.reserve"])
    absent += ["InteractionCleanup."+("manual" if cuts else "composed")]
    for name in absent:
        lists = substitute(lists,("``"+name+",","`GrowthReplay."+name+",") if "``"+name+"," in lists
                           else ("``"+name+"]","`GrowthReplay."+name+"]"))
    return (code("audit",(8,9))+"\n"+checks(slot)+code("audit",(28,38))+lists+
            (code("audit",(48,50)) if cuts else code("audit",(45,47)))+f"""
  let operations := {names([IC+s for s in OPS],"`")}
"""+code("audit",(53,62))+f"""      [(``InteractionCleanup.{op},``{op}Spec,``{op},``{op}Verified,``{op}Answer,{str(joint).lower()},{str(cuts).lower()})] do
"""+code("audit",(67,75))+f"""    checkPass env [``InteractionCleanup.shortfall] (noResult ++ banned)
      (op :: ``InteractionCleanup.reject :: need)
  checkParts env [`LoopInput] (original ++ previous ++ noResult)
    [``InteractionClient.factory,``{op}Verified]
  checkParts env [`LoopReview] [] [``InteractionCleanup.shortfall,``{op}Answer]
  logInfo "{markers(slot)[-1]}"

end GrowthReplay.InteractionLink
""")


def partial_audit(slot):
    _,_,op,joint,cuts = selection(slot)
    lists = code("controls",(77,97))
    # Keep the disabled constants as literal names, not required declarations.
    for name in (["explicitLoop"] if joint else ["derivedLoop"])+(
            ["Hand.finish"] if cuts else ["Composed.finish","Composed.release","Composed.issue","Composed.collect"]):
        lists = substitute(lists,("``"+name,"`"+PI+name))
    fam = op[0].upper()+op[1:]
    return (code("controls",(8,14))+"\n"+checks(slot)+lists+f"""  let routes := [(``{op},`Theseus.Tests.Interaction.{fam},{str(joint).lower()},{str(cuts).lower()})]
"""+code("controls",(102,103),(105,105) if joint else (104,104),(107,107) if cuts else (106,106),
             (108,124))+f"""  checkParts env [`LoopInput] old
    (roots ++ {"joint" if joint else "manual"} ++ {"composed" if cuts else "hand"})
  checkParts env [`LoopReview] (roots ++ [``execute]) [``lostAction,``unpaid]
"""+code("controls",(127,128))+f"""  logInfo "{markers(slot)[-1]}"

end Theseus.Tests.Interaction
""")


def audit(slot):
    return ("import LoopReview\nimport tests.framework.AuditParts\nimport tests.framework.invoke.Check\n\n"+
            (growth_audit if selection(slot)[0]=="growth" else partial_audit)(slot))


def static_support():
    same(str(Path(life.__file__).resolve()),str(ROOT/life.SELF),"installed lifetime reader")
    for path,pin in PINS.items():
        same(digest(ROOT/path),pin,"reviewed source "+path)
    graph,native = p.support("growth-combinations","partial-combinations","matching")
    graph[MINI+"Witness"] = dict(graph[MINI+"Witness"],compile=True)
    return graph,native


def cpp(case):
    files = life.checked_sources(case)
    if PROGRAM in case["graph"]:
        path = ROOT/case["graph"][PROGRAM]["path"]
        same([s for s in path.read_text().splitlines() if s.startswith("-- ") and " SHA256 " in s
              and not s.startswith("-- Declarations ")],["-- "+HEADER+" SHA256 "+digest(ROOT/HEADER)],
             "partial source")
        files.add(HEADER)
    return files


def ordered_checks(log,expected):
    # The previous split audit can observe two physical equation proofs. After
    # projection either they coalesce or checkParts verifies both occurrences.
    lines = log.splitlines()
    duplicate = "proof occurrence Theseus.Library.Mini.Grow.events.eq_1 in LoopReview also resolves in LoopInput"
    if lines==expected[:-1]+[duplicate,expected[-1]] and " growth " in expected[-1]:
        return lines
    same(lines,expected,"contract and proof checks")
    return lines


class LoopCleanup(p.Adapter):
    ROW = "loop-cleanup"
    POLICY = "b9d3992fb0a0022af235eb1e597bde10929bbd94f36c9c74a0b2e3329879330e"
    SELF,SITES,ARMS,MEASURED,AUDIT = SELF,SITES,ARMS,MEASURED,AUDIT
    endpoints = staticmethod(endpoints)
    controls = staticmethod(controls)
    support = staticmethod(static_support)

    def design(self,folder,slot,deps):
        texts = {MEASURED:application(slot),REVIEW:review(slot),AUDIT:audit(slot)}
        case = p.graph(folder,texts,deps,AUDIT)
        spine = p.links.restrict(MEASURED,case["graph"],case["native"])
        same(spine["order"],case["order"][:len(spine["order"])],"early controls")
        same(case["native"],{},"pretranslated units")
        need(all(not (m.startswith("Interaction") or m.startswith("tests.framework.partial.Interaction"))
                 for m in case["graph"]),"old interaction module")
        need(not ({REVIEW,AUDIT,MINI+"Witness","tests.framework.partial.Controls"} & spine["graph"].keys()),
             "review material visible to application")
        site,_,op,joint,cuts = selection(slot)
        growth = site=="growth"
        same((MINI+"Witness") in case["order"],growth,"growth witness")
        same(PROGRAM in spine["graph"],not growth,"partial method")
        same((MINI+"Program") in spine["graph"],growth,"growth program")
        data = texts[MEASURED]
        for family,selected in [(["inferred","explicit"] if growth else ["derivedLoop","explicitLoop"],joint),
                                (["composed","manual"] if growth else ["Composed","Hand"],cuts)]:
            decl = "namespace" if family[0]=="Composed" else "theorem"
            same([x for x in family if re.search(r"^"+decl+" "+x+r"\b",data,re.M)],
                 [family[0 if selected else 1]],"crossed feature")
        suffix = r" \(link : Header.Linked library p\) : Operation p" if growth else r" : Separate.Partial.Target"
        same(re.findall(r"^theorem ("+"|".join(OPS)+")"+suffix,data,re.M),[op],"crossed operation")
        return texts,case

    def inputs(self,case,slot,texts):
        return set(PINS)|cpp(case)

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"compiler order")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        return dict(proof=read_prints(logs[MEASURED],proof_names(slot)),
                    review=read_prints(logs[REVIEW],review_names(slot)),
                    checks=ordered_checks(logs[AUDIT],markers(slot)),types=targets(slot))

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,cpp(case))
        parts = {}
        for label,part in pieces(slot):
            parts[label] = parts.get(label,0)+n.lex(part,".lean")
        same(sum(parts.values()),bill["tokens"]["application"],"application split")
        bill["applicationSplit"] = parts
        e = endpoints(slot)
        bill["evidence"] = {"loop-adapters":[e["traversal"]],"cleanup-adapters":[e["cleanup"]]}
        return bill


runner = LoopCleanup()
project,sources = runner.project,runner.sources
bind,approved = runner.bind,runner.approved
produce,check = runner.produce,runner.check
