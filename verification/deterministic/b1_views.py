"""Public representation comparison. The open client takes the installed API at any view."""
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_projection as p
from b1_projection import ROOT, BASE, n, need, same, digest

SELF = BASE+"b1_views.py"
HERE = "tests/framework/views/"
SITES = ["queue","unique","reverse"]
HAND, BUNDLE, GENERATED = ARMS = ["handwritten","bundles","generated"]
MEASURED, CONTROL, AUDIT = "ViewInput ViewReject ViewAudit".split()
TEST = "Theseus.Tests."
NS = TEST+"ViewArm."
BRANCH = {"queue":"Queue","unique":"Unique","reverse":"IntList"}
UNITS = {
    "Queue.Library":["queue.hpp"],"Queue.A":["queue_a.cpp","queue.hpp"],"Queue.B":["queue_b.cpp","queue.hpp"],
    "Unique.Library":["unique_int.hpp"],"Unique.ProgramA":["unique_a.cpp","unique_int.hpp"],
    "Unique.ProgramB":["unique_b.cpp","unique_int.hpp"],"Unique.Interleaved":["unique_interleaved.cpp","unique_int.hpp"],
    "IntList.Library":["int_list.hpp"],"IntList.Program":["list.cpp","int_list.hpp"]}
PINS = {
    "tests/framework/views/Queue.lean":"dd27b359ce0fa9c0a17e194fd3eb3688e301e8ba81465edaa56312b8ddec77cd",
    "tests/framework/views/QueueDescription.lean":"51df572196fba26eb83215f5f1fe76aeffeeb025d7d4d4cc401e4044398779c9",
    "tests/framework/views/Unique.lean":"7a628db633320f2b29199cb7d411c6c064c3946a38d9bdddeec8a4059baf44a7",
    "tests/framework/views/Chain.lean":"cd881275bdd2156acf14a62e6fb3228ded36dea90d786a351832b7162bcbfea9",
    "tests/framework/views/ChainDescription.lean":"9cca13f6f1bcf6c4d8b625a1e433502196919d057cb16b70ab2ed02b7861d97e",
    "tests/framework/views/ChainLink.lean":"81f3b78dd666e672b169ac81921b0672b54d7cec76ff4c1a200fa64302694ae1",
    "Theseus/Framework/Structural.lean":"872bf742624d23609e1768ebb7aa789c757b2299e4edec9250f37f117cc05f0e",
    "Theseus/Framework/Segments.lean":"7e7f56998a3d09a2aad9ed086b7cfb3983aa54d67c49d7cdbb4de8ab422abe03",
    "Theseus/Framework/Wrapped.lean":"64e0f51b2edd5834dd1f6ec8444631e0bfc3cb3dae8fb2de7be8bf7606ef4826",
    "Theseus/Framework/RecursiveView.lean":"f8ef3576df94b0e7fa0422a25ae7b61b058848d0b8505c985176732b300b4f1c",
    "Theseus/Library/Queue/Representation.lean":"674cc19def907a0faa22371a8cac1d8a0c2b17ad0db68e0167b31e781eb69b4a",
    "Theseus/Library/Unique/Methods.lean":"5496cc913d699033c7e8e19573d6238e7b76df59bbdec72c5a9b7e95ea31558f",
    "Theseus/Library/Unique/Record.lean":"ad321fff644c525db482cc6cad988830b467c3ff4508fa4b68f6c775e1dac1bd",
    "Theseus/Library/IntList/View.lean":"90aed6243c7bc599e5d33bc6cbd8b599f807b601eebfd62b0d9879b44f91ef7d",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/invoke/Check.lean":"4622f7435258d33d016fbebfec9b18bbe9f444476be51f0ed50f557d296552d3",
}


def lines(name,*pieces):
    path = name if "/" in name else HERE+name+".lean"
    data = (ROOT/path).read_bytes()
    same(n.cov.digest(data),PINS[path],"template "+name)
    rows = data.decode().splitlines(True)
    need(all(1<=i<=j<=len(rows) for i,j in pieces),"unavailable source lines")
    return "".join("".join(rows[i-1:j]) for i,j in pieces)


def change(text,*edits):
    for old,new in edits:
        same(text.count(old),1,"replacement "+old)
        text = text.replace(old,new)
    return text


def sources_for(case):
    sources = set()
    for name,files in UNITS.items():
        mod = "Theseus.Library."+name
        if mod in case["graph"]:
            path = case["graph"][mod]["path"]
            actual = [s for s in (ROOT/path).read_text().splitlines() if s.startswith("-- ")
                      and " SHA256 " in s and not s.startswith("-- Declarations ")]
            srcs = ["examples/library/"+f for f in files]
            same(actual,["-- "+f+" SHA256 "+digest(ROOT/f) for f in srcs],"stale "+name)
            sources.update(srcs)
    return sources


def shape(slot):
    site,arm = slot["case"],slot["arm"]
    need(site in SITES and arm in ARMS,"view selection")
    return site,arm


def prints(names):
    return "".join("#print axioms "+s+"\n" for s in names)


def names(ns,quote="``"):
    return "["+",".join(quote+x for x in ns)+"]"


def check_spine(case,slot,measured,avoid):
    active = p.links.restrict(measured,case["graph"],case["native"])
    same(active["order"],case["order"][:len(active["order"])],"early controls")
    need(set(active["graph"]).isdisjoint(avoid),"old projection visible")
    same(case["native"],{},"unexpected translation")
    seen = [m for m in UNITS if "Theseus.Library."+m in active["graph"]]
    expected = [m for m in UNITS if m.startswith(BRANCH[slot["case"]]+".")
                and (m!="Unique.Interleaved" or slot["row"]=="matcher-adapter")]
    same(seen,expected,"native application identity")
    return set(active["graph"])


def allowed(log,expected):
    observed = []
    for line in log.splitlines():
        m = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
        need(m is not None,"unrecognized assumption report")
        axioms = m[2].split(", ") if m[2] else []
        need(len(axioms)==len(set(axioms)) and set(axioms)<={"propext","Classical.choice","Quot.sound"},
             "axiom inventory")
        observed.append([m[1],axioms])
    same([row[0] for row in observed],expected,"declaration order")
    return observed


# Rebuild the concrete records from the original law assignments. None of
# the three equivalent views is itself an operation or a client proof.
DIRECT = {"queue":("Queue/Representation",56,65),"unique":("Unique/Methods",14,29),
          "reverse":("IntList/View",52,62)}

BUNDLED_OWNER = """
def held (γ : GName) (s : Site) (q : Point) := iprop(
  owner γ s.root .auto ty 1 ∗ owner γ s.member .member (.ptr .int) 1 ∗
    cell γ s.field 0 (.ptr .int) .live (ptr q))

theorem heldEq : held = handle := by
  funext γ s q
  apply BIBase.BiEntails.to_eq
  simp only [held,handle,record,tickets,owner,cell]
  constructor
  · iintro ⟨R,M,X⟩; iframe
  · iintro ⟨R,M,X,-⟩; iframe

def generated : Unique.View := {concrete with
  hold := held
  distinct := by
    intro γ s d q r
    rw [heldEq]
    exact handle.exclusive}

theorem sameView : generated = concrete := by
  unfold generated concrete
  simp only [heldEq]
"""


def description(site,arm):
    if arm==HAND:
        src,lo,hi = DIRECT[site]
        return change(lines("Theseus/Library/"+src+".lean",(lo,hi)),
                      ("def concrete : View","def generated : "+BRANCH[site]+".View")) + """
theorem sameView : generated = concrete := rfl
"""
    if arm==BUNDLE:
        if site=="queue":
            return """def generated : Queue.View := {concrete with own := Framework.Wrapped.representation}

theorem sameView : generated = concrete := by
  rw [generated,Framework.Wrapped.representation_eq]
  rfl
"""
        if site=="unique":
            return BUNDLED_OWNER
        return "open ChainView (shape closed chain_eq)\n"+change(lines("Chain",(48,68)),
                ("def view : View","def generated : IntList.View"),("theorem view_eq : view","theorem sameView : generated"))
    if site=="queue":
        return change(lines("QueueDescription",(9,123)),("theorem generatedEq","theorem sameView"))
    if site=="unique":
        return change(lines("Unique",(10,95),(117,141)),("theorem generated_eq","theorem sameView"))
    return ("section\n"+lines("ChainDescription",(8,62))+"\nend\n"+
            change(lines("ChainLink",(10,46)),("theorem generated_eq","theorem sameView")))


def header(site,arm):
    if site=="queue":
        imports = lines("Queue",(1 if arm!=HAND else 2,5))
        if arm==GENERATED:
            imports += "import Theseus.Framework.Structural\n"
    elif site=="unique":
        imports = lines("Unique",(1 if arm==GENERATED else 2,4))
    else:
        imports = "import Theseus.Applications.ChainAPI\n"
        imports += "import Theseus.Library.IntList.Link\n" if arm==HAND else "import Chain\n"
        if arm==GENERATED:
            imports += "import Theseus.Framework.RecursiveView\n"
    return imports+"\nnoncomputable section\nnamespace "+NS[:-1]+"\n"


def view_api(site):
    return "CertifiedSpec" if site=="queue" else "Spec"


# The left hand endpoint is independent of the selected method proof.
CLIENTS = {
    "queue":[("A","clientA",0,"linkA","ClientA.caller rfl spec.sequential"),
             ("B","clientB",20,"linkB","ClientB.caller rfl spec.sequential")],
    "unique":[("A","programA",42,"linkA","Client.callerA entryA spec"),
              ("B","programB",20,"linkB","Client.callerB entryB spec")],
    "reverse":[("List","program",42,"linked","Client.verify entry (by decide) (by decide) spec")]}


def endpoint(site,x):
    return f"VerifiedMain {x[1]} (· = {x[2]}) (fun _ => False)"


def provide(site,arm):
    if site=="queue":
        return "  exact certified link\n"
    if site=="unique":
        return "  exact implementation link\n"
    return change(lines("ChainLink",(49,56)),
                  ("ChainView.reverseDerived","Applications.Nodes.reverse" if arm==HAND else "ChainView.reverseDerived"))


def application(slot):
    site,arm = shape(slot)
    api = view_api(site)
    text = header(site,arm)
    if arm!=GENERATED:
        text += "open Logic Logic.Indexed Library Library."+BRANCH[site]+" Iris Iris.BI\nlocal bi (IProp CppGF)\n"
    text += description(site,arm)+"\nend "+NS[:-1]+"\n\nnamespace "+NS[:-1]+"\n"
    text += f"""open Logic Library Library.{BRANCH[site]}
variable {{p : Program}}

theorem checked (link : Header.Linked library p) : {api} p generated := by
  rw [sameView]
"""+provide(site,arm)+f"""
theorem operation (link : Header.Linked library p) : ∃ V : View, V = concrete ∧ {api} p V :=
  ⟨generated,sameView,checked link⟩

theorem canonical (link : Header.Linked library p) : {api} p concrete := by
  obtain ⟨V,eq,spec⟩ := operation link
  exact eq ▸ spec

"""
    for x in CLIENTS[site]:
        label,program,_,link,body = x
        text += f"""theorem consume{label} {{V : View}} (spec : {api} {program} V) : {endpoint(site,x)} :=
  {body}

theorem close{label} : {endpoint(site,x)} := by
  obtain ⟨_,_,spec⟩ := operation {link}
  exact consume{label} spec

"""
    return text+"end "+NS[:-1]+"\n\n"+prints(reported(slot))


def endpoints(slot):
    site,_ = shape(slot)
    return dict(view=NS+"generated",law=NS+"sameView",operation=NS+"operation",
                client=[NS+"consume"+x[0] for x in CLIENTS[site]],
                link=[NS+"close"+x[0] for x in CLIENTS[site]])


def reported(slot):
    e = endpoints(slot)
    return [e["view"],e["law"],NS+"checked",e["operation"],NS+"canonical",*e["client"],*e["link"]]


def controls(slot):
    site,_ = shape(slot)
    q,u,v = TEST+"WrappedQueue.",TEST+"UniqueDescription.",TEST+"ChainView."
    facts = {"proof:overlap":q+"aliasAtBase","proof:wrong-phase":q+"wrongPhase","proof:stale-generation":q+"stale",
             "proof:garbage":u+"garbage","proof:duplicated-owner":u+"duplicate" if site=="unique" else q+"duplicateOwner"}
    if site=="reverse":
        facts.update({"proof:shared-child":v+"sharedChild","proof:cycle":v+"cycle"})
    if site=="queue":
        facts["proof:missing-empty-allocation"] = q+"missingAllocation"
    if site=="unique":
        facts["proof:self-move-as-distinct"] = u+"selfAsDistinct"
    return facts


def supplementary(site):
    owner,roots = {"queue":("WrappedQueue","borrowEmpty wrapped boundary replaceAtBase capacity returnStorage push"),
        "unique":("UniqueDescription","bundle cleanup movePair selfMove"),
        "reverse":("ChainView","cut rejoin exposeFirst acyclic equalPayloads")}[site]
    return [TEST+owner+"."+s for s in roots.split()]


def reject(slot):
    site,_ = shape(slot)
    text = "import ViewInput\nimport Queue\nimport Unique\n"
    if site=="reverse":
        text += "import Chain\n"
    # Give this review module an actual proof payload as well as print reports.
    return text+"""
namespace Theseus.Tests.ViewReview
open Logic Library
theorem noOrder : ¬ Circular.Represents WrappedQueue.sample 4 [20,10] := WrappedQueue.wrongOrder
end Theseus.Tests.ViewReview

"""+prints([*controls(slot).values(),*supplementary(site)])

def requirements(slot):
    site,arm = shape(slot)
    banned,used = ["Theseus.initial_sound","Theseus.RollbackTrace.record_sound","Theseus.Tests.ViewReview"],[]
    used += [NS+"generated",NS+"sameView",NS+"checked"]
    if arm!=GENERATED:
        banned += ["Theseus.Framework.Structural.Shape.Valid.preserve"]
    else:
        used += ["Theseus.Framework.Structural.Shape.Valid.preserve"]
    if site=="queue":
        banned += [TEST+"QueueDescription",TEST+"WrappedQueue"]
        used += ["Theseus.Library.Queue.certified"]
        if arm==HAND:
            banned += ["Theseus.Framework.Wrapped"]
        else:
            used += ["Theseus.Framework.Wrapped.representation_eq"]
        if arm==GENERATED:
            used += [NS+x for x in ("agrees","preserve","packed","body")]
    elif site=="unique":
        banned += [TEST+"UniqueDescription"]
        used += ["Theseus.Library.Unique.implementation"]
        if arm==BUNDLE:
            used += [NS+"heldEq",NS+"held"]
        if arm==GENERATED:
            used += [NS+x for x in ("receiver","registration","handleEq","valid")]
    else:
        banned += [TEST+"ChainDescription",TEST+"ChainView.client",TEST+"ChainView.reverse",
                   "Theseus.Applications.Nodes.implementation","Theseus.Applications.Nodes.invoke",
                   "Theseus.Library.IntList.implementation","Theseus.Library.IntList.invoke_spec",
                   "Theseus.Library.IntList.verified","Theseus.Library.IntList.complete"]
        used += ["Theseus.Applications.Nodes.reversePath"]
        if arm==HAND:
            banned += [TEST+"ChainView"]
            used += ["Theseus.Applications.Nodes.reverse"]
        else:
            banned += ["Theseus.Applications.Nodes.reverse"]
            used += [TEST+"ChainView."+x for x in ("reverseDerived","recovered","assemble","turn","redirect")]
            if arm==BUNDLE:
                used += [NS+"own_eq",TEST+"ChainView.closed"]
            else:
                used += [NS+x for x in ("description","realization","frame","original")]
    return banned,used


def targets(slot):
    site,_ = shape(slot)
    api = view_api(site)
    prefix = "∀ {p : Program}, Header.Linked library p → "
    types = {"generated":"View","sameView":"ViewArm.generated = concrete",
             "checked":prefix+api+" p ViewArm.generated",
             "operation":prefix+"∃ V : View, V = concrete ∧ "+api+" p V",
             "canonical":prefix+api+" p concrete"}
    for x in CLIENTS[site]:
        types["consume"+x[0]] = "∀ {V : View}, "+api+" "+x[1]+" V → "+endpoint(site,x)
        types["close"+x[0]] = endpoint(site,x)
    return types


def audit(slot):
    site,arm = shape(slot)
    banned,used = requirements(slot)
    checks = "".join("#cpp_expect ViewArm."+k+" : "+v+"\n" for k,v in targets(slot).items())
    controls_and_laws = list(controls(slot).values())+supplementary(site)
    result = f"""import ViewReject
import tests.framework.invoke.Check

namespace Theseus.Tests.ViewReview
open Lean Logic Library Library.{BRANCH[site]}

{checks}
set_option maxHeartbeats 18000000
run_meta do
  let env ← getEnv
  let noReuse := {names(banned,"`")}
  checkPass env [``ViewArm.operation] noReuse {names(used)}
  checkPass env [``ViewArm.canonical] noReuse [``ViewArm.operation]
  checkModules env [`ViewInput] noReuse {names(reported(slot))}
  checkModules env [`ViewReject] [] [``noOrder,``WrappedQueue.wrongOrder]
  checkPass env {names(controls_and_laws)} [] []
"""
    for x in CLIENTS[site]:
        label,prog,_,link,_ = x
        caller = {"queue":"Client"+label+".caller","unique":"Client.caller"+label,"reverse":"Client.verify"}[site]
        result += f"""  checkPass env [``ViewArm.consume{label}]
    [``ViewArm.generated,``ViewArm.operation,``ViewArm.checked] [``{caller}]
  checkPass env [``ViewArm.close{label}] noReuse
    [``ViewArm.consume{label},``ViewArm.operation,``{prog},``{link}]
"""
    return result+f'  logInfo "checked views {site} {arm}"\n\nend Theseus.Tests.ViewReview\n'


class Views(p.Adapter):
    ROW = "views"
    POLICY = "0bc703b7923d811f9593e49f74050c9c37057103956922569ccae31e0e06349a"
    SELF,SITES,ARMS,MEASURED,AUDIT = SELF,SITES,ARMS,MEASURED,AUDIT
    endpoints = staticmethod(endpoints)
    controls = staticmethod(controls)

    def support(self):
        for path,pin in PINS.items():
            same(digest(ROOT/path),pin,"view origin "+path)
        return p.support("views","matching")

    def design(self,folder,slot,deps):
        texts = {MEASURED:application(slot),CONTROL:reject(slot),AUDIT:audit(slot)}
        case = p.graph(folder,texts,deps,AUDIT)
        nodes = check_spine(case,slot,MEASURED,
            {"ViewsAudit","ChainLink","ChainDescription","Queue","QueueDescription","Unique",CONTROL,AUDIT})
        site,arm = shape(slot)
        same("Theseus.Framework.Structural" in nodes,arm==GENERATED,"structural synthesis")
        same("Chain" in nodes,site=="reverse" and arm!=HAND,"segment support")
        same("Theseus.Framework.Wrapped" in nodes,site=="queue" and arm!=HAND,"wrapped support")
        return texts,case

    def inputs(self,case,slot,texts):
        return set(PINS)|sources_for(case)

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"compilation scope")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        site,arm = shape(slot)
        required = ["matched "+NS+k for k in targets(slot)]+[f"checked views {site} {arm}"]
        same(logs[AUDIT].splitlines(),required,"type and proof checks")
        return dict(positive=allowed(logs[MEASURED],reported(slot)),checks=required,
                    review=allowed(logs[CONTROL],[*controls(slot).values(),*supplementary(site)]))

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,sources_for(case))
        site,arm = shape(slot)
        block = description(site,arm)
        before,after = texts[MEASURED].split(block)
        parts = dict(zip(["imports","descriptionAndLaws","installationAndClients"],
                         [n.lex(t,".lean") for t in (before,block,after)],strict=True))
        same(sum(parts.values()),bill["tokens"]["application"],"definition charge")
        bill["applicationSplit"] = parts
        # Shared documents contain more than one law. These are overlapping
        # references into the price table, never additional token totals.
        original = "Theseus.Library."+DIRECT[site][0].replace("/",".")
        bill["evidence"] = {"descriptions":[MEASURED],"overrides":[] if arm==HAND else [MEASURED],
                            "instances":[MEASURED],"phase-laws":[original],
                            "frame-laws":[original]+(["Theseus.Framework.Structural"] if arm==GENERATED else [])}
        need(all(m in case["graph"] for group in bill["evidence"].values() for m in group),"absent law charge")
        return bill


runner = Views()
project,sources = runner.project,runner.sources
bind,approved = runner.bind,runner.approved
produce,check = runner.produce,runner.check
