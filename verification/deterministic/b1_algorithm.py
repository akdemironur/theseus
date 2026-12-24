"""Public search and count, specialized construction, manual laws and checked schema."""
import re

import b1_projection as b
from b1_projection import need, same
from b1_projected_laws import TEST, FW, PARTS, Reviewed, add, chunk, unique, flatten, prints, read

PINS = {
    "Theseus/Applications/Seek/Body.lean":"4bf3063259700dd6e7d4e6d7c30446bd257e90efa5103295d3a8b081c4592ac5",
    "Theseus/Applications/Seek/SelectedAt.lean":"b63399c15b843ac72a7e631432fded4a62087f66742020fa2e4be2169b8229ef",
    "Theseus/Applications/SeekGuarded.lean":"6af8706456b1ca2865801cd5d11982e6f8485a828c03876bbd92f5b719c54177",
    "Theseus/Applications/SeekWitness.lean":"62eafc0429b5ff8b7edafe1ab7d15b71263261593a3283b4ad4490c74aee0699",
    "Theseus/Framework/Algorithm.lean":"2cdb3bef4fdb9c3702fc88884e349af617147d60e74dc40939cf9412ce00cb0d",
    "Theseus/Framework/AlgorithmBranch.lean":"b5917c60010fddb878ab105e0cb2e34fa93974ba39a83f3e9123510f9c756bc1",
    "Theseus/Framework/AlgorithmCount.lean":"4657efbb848d5aa561ae063220393464d9ddaac1c6b807b01637b8ad37482496",
    "Theseus/Framework/AlgorithmFrame.lean":"887a2fbe4a403e11420d59f039dafd669c4d5af0434542214135854c596c13fa",
    "Theseus/Framework/AlgorithmInvocation.lean":"3d7bee397a65ff40c49f2b439052f8ac92cb43deab833af8e8e22efafacb98a3",
    "Theseus/Framework/AlgorithmOperators.lean":"411d713974c7566cc3140b008dc68d53149397764ad1bcfa5660bcf2630bfe52",
    "Theseus/Framework/AlgorithmRange.lean":"b27d30997649a561e9f72ea476c418edc2f66b0a764cafbf3c04fcffb4226616",
    "Theseus/Framework/AlgorithmTemplate.lean":"a4a48da4799afc656180cb55152c06baa4682e61a9d9fe5e691a845ea56be9cb",
    "Theseus/Framework/AlgorithmTraversal.lean":"d78b0064f42f3356bd29534a2d6e5a2abe12378f6d59a0b5f561a2ac5df60fe2",
    "Theseus/Inputs/Search.lean":"12575413c26b992e09e0f070f5aa7f269c9d1da277e77071c48fb9c989d6bf63",
    "Theseus/Library/Search/Cursor.lean":"18aae7a639a9f0a3cd49148e243224971ff01b48e820be6e24781c2d4130cc75",
    "Theseus/Library/Search/Library.lean":"747a3b39dcbaadd634f4fce8bbd4ab0fd8153d402d808f7478fb4371373745c1",
    "Theseus/Library/Search/Pointer.lean":"530325508e4b018483c4c30891dfe45fcaf2deb78350bf85a102da3fe4d5f07f",
    "examples/deterministic/a/accumulator.hpp":"e81b2bb3a99f80898b6f981c96824d67d69d5b07a38fdfb93f49e804f58bba0a",
    "examples/deterministic/accumulation.hpp":"0ae56f1254d34e164125ab8d781bc2d2a50c9096cdfaac0492dbd74fb82acd16",
    "examples/deterministic/count.hpp":"1bafdb711a10434beba9c9e5ef3e3853578c100736223d62bb5015b7be8f71e9",
    "examples/library/search.hpp":"fc0122b94574085537441ad12405606770140cd5bd938b85aa6c75b2f37f1116",
    "examples/library/search_cursor.cpp":"5ba8ea482019e27fbadfdf9d9a7b480d93cd952f9e3f41797aa445363816f7f0",
    "examples/library/search_pointer.cpp":"787bb5e598e8c24b9599e2a99a2251bd53691b69b048f67e6b6c16848d2acfbc",
    "examples/library/search_selection.cpp":"179ae30ac576ab9265e087d78daf449d621f78ad3dc6acbe946b3706aa8e3c38",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/algorithms/CountAtSite.lean":"4358686156724e89f6926134d96653efd2e18b8c54c2f16d13e67bfa4373176a",
    "tests/framework/algorithms/CountCallSelection.lean":"d50b87b0f6a14b117941a2194da8f2a071002b74320296481176f28befe92e09",
    "tests/framework/algorithms/CountControls.lean":"2f4271d55673bbcf76c5f0286894a4bd6fbd359a80054e9a6941bf47b59df7fd",
    "tests/framework/algorithms/CountExpressions.lean":"e48a985942a766a231363a7bb266696878464cddbeb9ea5613a048a96d2b23c4",
    "tests/framework/algorithms/CountReached.lean":"c7ef61ab414eaab706974e7eb64ec2650b9d44db76d945cb8c026042925b2848",
    "tests/framework/algorithms/CountResolve.lean":"6f35428e68eac4e5f47729093668ff6cde15a78d41bd35fa1ff12a7cb5ee4cc2",
    "tests/framework/algorithms/CountRuns.lean":"1e140ed2e8672f63c3b2f365945c9c615cdf8a855773bb6557fc69c6d29a02d9",
    "tests/framework/algorithms/CountSelection.lean":"7b1e3886c6f390eb1943e8a67c3afbd625772705ab0c06881a81af35940e9e7c",
    "tests/framework/algorithms/SeekClientAudit.lean":"545b746ebfc97bb673ec8fcaf6955ed5269193aaf2467de00ceaa82d4f67a8f7",
    "tests/framework/algorithms/SeekClientLink.lean":"2d9b1fe30844f7a0f09d420a13fb04d91f6f5d2aff5ffa9f729525a7fe55364e",
    "tests/framework/algorithms/SeekControls.lean":"e7f6fca0addbecf35122e635ec88f34749bdbd4fe2c91b07bb35a7ecf5ebce96",
    "tests/framework/algorithms/SeekInstances.lean":"dadb7695abd978411633a5cc68b162124cfe32374b2e4af0cb5cab4de219bf76",
    "tests/framework/algorithms/SeekRuns.lean":"5b0832a8b90a4d093da166d8f9c2ba6e53f19ea43a3969dacb8ef132ef68305b",
    "tests/framework/algorithms/SeekSchema.lean":"2e8ad60575a1c8a95d4aa313d0edf0070e4331a8db99ec2267b2262e652897b2",
    "tests/framework/search_guarded.cpp":"8fa5f8e4de1035684fc795d1ef7cba057eb1a9502ecc757ecb1687de24c75263",
}
INPUT, LINK, CONTROL, AUDIT = "AlgorithmInput","AlgorithmLink","AlgorithmControl","AlgorithmAudit"
DIRECT, MANUAL, SCHEMA = "specialized","manual-record","checked-schema"
A = TEST+"algorithms/"
BODY = "Theseus/Applications/Seek/Body.lean"
SELECT = "Theseus/Applications/Seek/SelectedAt.lean"
OPS = FW+"AlgorithmOperators.lean"
TESTS = "Theseus.Tests."
S, C = TESTS+"TrialSearch.", TESTS+"TrialCount."
CLIENT = "Theseus.Applications.SeekClient."
SEEK = "Theseus.Applications.Seek."
LIBRARY = "Theseus.Library.Search."
ALGORITHM = "Theseus.Framework.Algorithm."
COUNT = ALGORITHM+"Count."
STACK, SITE = TESTS+"CountStack.",TESTS+"CountAtSite."
CALLS = TESTS+"CountCallSelection."
CHECKED = TESTS+"SeekSchema."
KINDS = ["signed","unsigned"]
MODES = ["raw","object"]
CLIENTS = ["Pointer","Cursor","Guarded"]
SOURCES = ["examples/library/search.hpp","examples/library/search_selection.cpp"]


def src(name):
    return read(PINS,A+name+".lean")


def search(arm):
    ns=S[:-1]
    code=src("SeekInstances")
    signature=chunk(code,"theorem contract ","  letI := locations c")
    signature=unique(signature,"theorem contract ","theorem operation ")
    setup="import Theseus.Applications.Seek.SelectedAt\n"
    if arm==SCHEMA:
        setup+="import SeekSchema\n"
    else:
        setup+="import Theseus.Applications.Seek.Body\n"
    setup+="namespace "+ns+"\nopen Framework Applications.Seek Library Library.Search Logic Logic.Indexed\n"
    if arm==SCHEMA:
        setup+="open Framework.Algorithm SeekSchema\n"
        dictionary=chunk(code,"def input ","theorem contract ")
        operation=unique(chunk(code,"theorem contract ","theorem operations "),"theorem contract ","theorem operation ")
    elif arm==MANUAL:
        dictionary=chunk(read(PINS,SELECT),"theorem instantiatedAt ","end Theseus.Applications.Seek")
        dictionary=unique(dictionary,"theorem instantiatedAt ","theorem manual ")
        operation=signature+"  @genericAt (locations c) _ _ _ (manual link c) c.layout\n\n"
    else:
        dictionary=""
        operation=signature+"""  by
  letI := locations c
  have checked := instantiatedAt link c
  have layout := c.layout
"""+chunk(read(PINS,BODY),"  constructor\n","omit labels in")
        operation=unique(operation,":=\n  by\n",":= by\n")
    return dict(setup=setup,dictionary=dictionary,operation=operation,close="end "+ns+"\n")


def client():
    code=src("SeekClientLink")
    imports=chunk(code,"import SeekInstances","/-!")
    body=chunk(code,"namespace Theseus.Tests.SeekSchema.Client","#print axioms guardedLink")
    same(body.count("(contract "),3,"client applications")
    return (unique(imports,"import SeekInstances","import "+INPUT)+
            unique(body,CHECKED+"Client",S[:-1]).replace("(contract ","(operation ")+
            "end "+S[:-1]+"\n")


def outcomes():
    return """import AlgorithmLink
import SeekControls
import SeekClientLink
import Theseus.Applications.SeekWitness

namespace Theseus.Tests.TrialSearch
open Applications.SeekClient Library.Search
"""+chunk(src("SeekClientAudit"),"theorem exactPointer ","#print axioms exactPointer")+"""
open Framework SeekSchema.Controls
def dropStep : Stmt → Stmt
  | .block [a,b,.loop guard _ inc first,c] => .block [a,b,.loop guard .skip inc first,c]
  | s => s

def erased : Algorithm.Schema :=
  {sample with fn := {sample.fn with body := dropStep sample.fn.body}}
theorem erasedEffect : ¬Algorithm.Checked library erased := by
  intro bad
  have old := (SeekSchema.success .int4 .object).body
  have eq : sample.fn = erased.fn := Option.some.inj (old.symm.trans bad.body)
  have diff := congrArg (fun s => match s with
    | Stmt.block [_,_,.loop _ .skip _ _,_] => true
    | _ => false) (congrArg Func.body eq)
  change false = true at diff
  cases diff

end Theseus.Tests.TrialSearch
"""


def instance(kind,mode):
    return "typed"+kind.title()+mode.title()


def specialized(raw):
    tail=chunk(raw,"  · intro b hb","  · cases t <;> cases r <;> decide")
    code=""
    names=[]
    for t in KINDS:
        for r in MODES:
            name=instance(t,r)
            names.append(name)
            code+=f"""theorem {name} : Accepted Pair.a (dict .{t} .{r}) := by
  let d := dict .{t} .{r}
  refine ⟨⟨rfl,?_,?_,by decide,?_,?_⟩,by decide,by decide⟩
"""
            if r=="raw":
                code+="""  · intro f hf
    change f ∈ ([] : List Func) at hf
    cases hf
  · intro f hf
    change f ∈ ([] : List Record) at hf
    cases hf
"""
            else:
                code+="""  · intro f hf
    change f ∈ [d.deref,d.increment,d.unequal] at hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> rfl
  · intro f hf
    change f ∈ [d.layout] at hf
    have eq := List.mem_singleton.mp hf
    subst f
    rfl
"""
            code+=tail+"\n"
    return code+"""theorem chosen (t : Library.Search.Scalar) (r : Library.Search.Mode) :
    Accepted Pair.a (dict t r) := by
  cases t <;> cases r <;> first | """+" | ".join("exact "+name for name in names)+"\n\n"


def count(arm):
    raw=src("CountSelection")
    setup=("import CountResolve\n" if arm==SCHEMA else
           "import CountSelection\nimport Theseus.Framework.AlgorithmInvocation\n")
    setup+="""
namespace Theseus.Tests.TrialCount
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection
open Library Logic Logic.Iter Logic.Indexed
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

"""
    laws=""
    if arm==MANUAL:
        dictionary=unique(chunk(raw,"theorem accepted ","theorem exactSelection "),
            "theorem accepted ","theorem chosen (t : Library.Search.Scalar) (r : Library.Search.Mode) ")
        laws=unique(chunk(read(PINS,OPS),"theorem Accepted.provider ","end Theseus.Framework.Algorithm.Count"),
                    "theorem Accepted.provider ","theorem laws {p : Program} {d : Dict} ")
        realize="(laws ok).generic ok"
    elif arm==SCHEMA:
        dictionary="""theorem chosen (t : Library.Search.Scalar) (r : Library.Search.Mode) :
    Accepted Pair.a (dict t r) := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := CountCallSelection.agreement t r (CountCallSelection.decision t r)
  exact ok

"""
        realize="ok.implementation"
    else:
        dictionary=specialized(raw)
        realize="ok.provider.generic ok"
    operation=f"""theorem realize {{p : Program}} {{d : Dict}} (ok : Accepted p d) : Spec p d :=
  {realize}

theorem operation (t : Library.Search.Scalar) (r : Library.Search.Mode) :
    Spec Pair.a (dict t r) := realize (chosen t r)

theorem contract (t : Library.Search.Scalar) (r : Library.Search.Mode)
    {{p : Program}} (link : Header.Linked Pair.a p) : Spec p (dict t r) :=
  realize ((chosen t r).link link)

end Theseus.Tests.TrialCount
"""
    return dict(setup=setup,dictionary=dictionary,operatorLaws=laws,operation=operation)


def stack(arm):
    source=src("CountAtSite")
    head=chunk(source,"namespace Theseus.Tests.CountAtSite","abbrev Site")
    head+="variable {t : Kind} {r : Mode} {m : Memory}\n\n"
    site=chunk(source,"theorem rule ","def fixture ")
    agree="  obtain ⟨_,_,_,_,_,_,ok⟩ := CountCallSelection.agreement t r (CountCallSelection.decision t r)\n"
    same(site.count(agree),2,"selection at indexed and operational cuts")
    site=site.replace(agree,"",1).replace(agree,"  have ok := TrialCount.chosen t r\n")
    site=unique(site,"theorem rule ","theorem currentRule ")
    site=unique(site,"theorem evaluate ","theorem currentEvaluate ")
    site=unique(site,"ok.implementation.apply ","(TrialCount.operation t r).apply ")
    if arm==MANUAL:
        site=unique(site,"ok.provider.evaluate ","(TrialCount.laws ok).evaluate ")
    # Retain the public Sequence and Round definitions verbatim at the common import.
    path=src("CountReached")
    at=chunk(path,"namespace Theseus.Tests.CountStack","def reply ")
    at+=chunk(path,"variable {t : Kind}","theorem Round.next ")
    at+=chunk(path,"theorem runOne ","def k4 ")
    at+=chunk(path,"set_option maxRecDepth ","def writes ")
    at+=chunk(path,"theorem reached :","/-- Place the first cursor")
    at=unique(at,"CountAtSite.evaluate ","CountAtSite.currentEvaluate ")
    for name in ("runOne","firstCall","secondCall","thirdCall","fourthCall","reached"):
        same(at.count(name), {"runOne":5,"reached":1}.get(name,2),"call path "+name)
        at=re.sub(r"\b"+name+r"\b","current"+name[0].upper()+name[1:],at)
    return ("import AlgorithmInput\nimport CountReached\n"+head+site+"end "+SITE[:-1]+
            "\n\n"+at+"end "+STACK[:-1]+"\n")


class Algorithm(Reviewed):
    ROW,SELF="algorithm",b.BASE+"b1_algorithm.py"
    SITES,ARMS=["search","count"],[DIRECT,MANUAL,SCHEMA]
    POLICY="8f599c6f4463af869e30a7053c841b2fa90552930cd816030d915e41523c8273"
    MEASURED,AUDIT,PINS=INPUT,AUDIT,PINS
    EMBEDDED={
        LIBRARY+"Library":SOURCES,
        LIBRARY+"Pointer":["examples/library/search_pointer.cpp",*SOURCES],
        LIBRARY+"Cursor":["examples/library/search_cursor.cpp",*SOURCES],
        "Theseus.Applications.SeekGuarded":["tests/framework/search_guarded.cpp",*SOURCES]}

    def support(self):
        graph,native=b.support("seek","clients","count")
        add(graph,PARTS,True)
        return graph,native

    def archives(self,site):
        if site=="search":
            return {SELECT,BODY,A+"SeekInstances.lean",A+"SeekClientLink.lean",A+"SeekClientAudit.lean"}
        return {OPS,A+"CountSelection.lean",A+"CountAtSite.lean",A+"CountReached.lean"}

    def endpoints(self,slot):
        arm=slot["arm"]
        if slot["case"]=="search":
            realization={DIRECT:[SEEK+"instantiatedAt"],MANUAL:[S+"manual"],
                         SCHEMA:[S+"success",CHECKED+"expand",CHECKED+"recover"]}[arm]
            return dict(algorithm=[SEEK+"Operations.traverse"],realization=realization,
                operation=[S+"operation"],link=[S+p+c for p in ("verified","safe","exact") for c in CLIENTS],
                witness=[CLIENT+"witness"+c for c in CLIENTS])
        laws=C+"laws" if arm==MANUAL else COUNT+"Accepted.provider"
        return dict(algorithm=[COUNT+"Operations.traverse",COUNT+"Operations.generic"],
            realization=[C+"chosen",laws,C+"realize"],operation=[C+"operation",C+"contract"],
            link=[SITE+"currentRule",SITE+"currentEvaluate",STACK+"currentReached"],
            witness=[TESTS+"CountRuns.witness",TESTS+"CountExpressions.witness"])

    def controls(self,slot):
        names=["changed-field","changed-comparison","changed-conversion","changed-effect",
               "changed-dispatch","capture","missing-operand"]
        if slot["case"]=="search":
            p=CHECKED+"Controls."
            roots=[[p+"fieldChanged"],[p+"comparisonChanged"],[p+"resultChanged"],
                   [S+"erasedEffect",p+"noExtra",p+"terminal",p+"outcomes"],[p+"changedDispatch"],
                   [p+"capture"],[p+"missingOperand"]]
        else:
            p=TESTS+"CountControls."
            roots=[[p+"wrongField",p+"wrongPosition"],[p+"comparison",p+"orders",p+"missingOrder"],
                   [p+"conversion",p+"overflow"],[p+"effect",p+"wrongCharge",STACK+"noReplay"],
                   [p+"wrongOverload",p+"changedOperator",p+"abi",CALLS+"crossed",CALLS+"ambiguous"],
                   [p+"capture"],[p+"missingOperand",CALLS+"operandPath"]]
        return {"selection:"+n:r for n,r in zip(names,roots,strict=True)}

    def sections(self,site,arm):
        return search(arm) if site=="search" else count(arm)

    def body(self,site,arm):
        slot=dict(case=site,arm=arm)
        link=client() if site=="search" else stack(arm)
        late=(outcomes() if site=="search" else
              "import AlgorithmLink\nimport CountControls\nimport CountCallSelection\n")
        log=prints(flatten(self.endpoints(slot))+flatten(self.controls(slot)))
        return {INPUT:"".join(self.sections(site,arm).values()),LINK:link,CONTROL:late+log}

    def boundary(self,case,site,arm):
        prefix=b.links.restrict(INPUT,case["graph"],case["native"])
        same(case["order"][:len(prefix["order"])],prefix["order"],"measured prefix")
        names=set(prefix["graph"])
        need(names.isdisjoint({"SeekInstances","SeekClientLink","SeekControls","CountExpressions",
            "CountRuns","CountReached","CountControls","CountAtSite","CountCallSelection",
            "Theseus.Applications.SeekWitness",LINK,CONTROL}),"caller in algorithm")
        schema="SeekSchema" if site=="search" else "CountResolve"
        same(schema in names,arm==SCHEMA,"schema import")
        same(sorted(case["native"]),[] if site=="search" else ["A"],"native inputs")

    def evidence(self,site,arm):
        slot=dict(case=site,arm=arm)
        ctrl=flatten(self.controls(slot))
        ep=self.endpoints(slot)
        if site=="search":
            return seek_evidence(arm,ctrl,ep)
        return count_evidence(arm,ctrl,ep)


def seek_evidence(arm,ctrl,ep):
    old=[CHECKED+"contract",CHECKED+"Client",CHECKED+"Controls",SEEK+"implementation",
         SEEK+"implementationAt",LIBRARY+"implementation"]
    need_ops=ep["realization"]+[SEEK+x for x in
        ("selectedAt","Raw.dispatch","Objects.dispatch","Operations.traverse")]
    ban=old+ep["witness"]+["Theseus.Library.Execution.witness"]
    if arm==DIRECT:
        ban+=[SEEK+"genericAt",CHECKED[:-1]]
    else:
        need_ops.append(SEEK+"genericAt")
        ban.append(SEEK+"instantiatedAt")
        if arm==SCHEMA:
            need_ops+=[CHECKED+"realize",ALGORITHM+"Checked.link"]
        else:
            ban.append(CHECKED[:-1])
    root=S+"operation"
    checks=[(root,ban,need_ops)]
    types=[(root,CHECKED+"contract")]
    for c in CLIENTS:
        link=(S+"guardedLink" if c=="Guarded" else LIBRARY+"link"+c)
        caller=CLIENT+c.lower()+"Caller"
        verified,safe,witness,exact=S+"verified"+c,S+"safe"+c,CLIENT+"witness"+c,S+"exact"+c
        checks+=[(verified,ban,[link,caller,root]),
                 (safe,ban,[verified,"Theseus.Logic.VerifiedMain.normal","Theseus.Logic.adequacy"]),
                 (caller,old+ep["witness"]+[root,link],[]),
                 (witness,old+[root,caller,verified,safe],["Theseus.Library.Execution.witness"]),
                 (exact,old,[verified,witness,"Theseus.Logic.VerifiedMain.only"])]
        types+=[(x,CHECKED+"Client."+x.removeprefix(S)) for x in (verified,safe)]
    groups=[([INPUT,LINK],ban,[root,*[S+"safe"+c for c in CLIENTS]]),
            ([CONTROL,"SeekControls"],[],ctrl+[S+"exact"+c for c in CLIENTS])]
    return checks,types,groups


def count_evidence(arm,ctrl,ep):
    old=[TESTS+n for n in ("CountControls","CountRuns.contract","CountRuns.instanceCall",
          "CountExpressions.rule","CountExpressions.operands","CountCallSelection.invoke",
          "CountCallSelection.contract","SeekSchema","CountStack.noReplay")]
    prior=["runOne","firstCall","secondCall","thirdCall","fourthCall","reached"]
    site=["rule","evaluate"]
    old+=[STACK+x for x in prior]+[SITE+x for x in site+["fixture","exactRange","atOriginal","shifted"]]
    old+=[TESTS+p+"."+n for p in ("CountRuns","CountExpressions") for n in ("range","memory","input","prepared")]
    old+=["Theseus.Library.Execution","Theseus.run","Theseus.initial_sound",SEEK[:-1]]
    required=[C+"chosen",C+"realize"]+[COUNT+n for n in
        ("Operations.generic","Operations.invoke","Operations.traverse","Operations.body",
         "Operations.compare","Operations.branch","Ready.increment","Ready.finish","Final.restore",
         "Accepted.objectAccess","Accepted.objectMove","Accepted.objectTest")]
    blocked=old+ep["witness"]
    if arm==SCHEMA:
        choice=[CALLS+"agreement",CALLS+"decision",CALLS+"fromBody",TESTS+"CountSelection.accepted"]
        required+=[COUNT+"Accepted.implementation"]
    else:
        choice=[C+instance(t,r) for t in KINDS for r in MODES] if arm==DIRECT else []
        blocked+=[CALLS[:-1],TESTS+"CountSelection.accepted",COUNT+"Accepted.implementation"]
    provider=C+"laws" if arm==MANUAL else COUNT+"Accepted.provider"
    if arm==MANUAL:
        blocked.append(COUNT+"Accepted.provider")
    required+=choice+[provider]
    at=SITE+"currentRule"
    ev=SITE+"currentEvaluate"
    checks=[(C+"operation",blocked,required),(C+"contract",blocked,required+[COUNT+"Accepted.link"]),
            (at,blocked,[C+"operation",SITE+"arguments",TESTS+"CountExpressions.site",COUNT+"Spec.apply"]),
            (ev,blocked,[C+"chosen",SITE+"arguments",provider,COUNT+"Operations.evaluate"]),
            (STACK+"currentReached",blocked,[ev,STACK+"preparedStack",STACK+"retireAll",
              *[STACK+"current"+x[0].upper()+x[1:] for x in prior[:-1]],COUNT+"Operations.traverse",
              "Theseus.Framework.LifetimeComposition.progress"]),
            (ep["witness"][0],[C[:-1],at,ev,STACK+"currentReached"],[COUNT+"Operations.invoke"]),
            (ep["witness"][1],[C[:-1],at,ev,STACK+"currentReached"],
             [COUNT+"Operations.evaluate","Theseus.Logic.Arguments.call3_last"])]
    types=[(C+"contract",TESTS+"CountRuns.contract"),(C+"chosen",TESTS+"CountSelection.accepted")]
    types += [(ns+"current"+name[0].upper()+name[1:],ns+name) for ns,names in
              [(SITE,site),(STACK,prior)] for name in names]
    groups=[([INPUT,LINK],blocked,[C+"operation",C+"contract",at,ev,STACK+"currentReached"]),
            (["CountControls","CountReached","CountRuns","CountExpressions","CountCallSelection"],
             [C[:-1],at,ev,STACK+"currentReached"],ctrl+ep["witness"])]
    return checks,types,groups


assign=Algorithm()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
