"""Produce short-circuit clients with two active owners and checked restoring loans."""
import re
import b1_mode_pure as common
import b1_mode_views as views
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_spatial.py"
MODE,FAMILY="spatial","list"
SEED=122100
HEADER,LIBRARY=views.HEADER,views.LIBRARY
LOCAL,FLAGS,NATIVE=views.LOCAL,views.FLAGS,views.NATIVE
BASE="tests/framework/planner/"
GUARD,NEG,AUDIT=[BASE+"Guard"+name+".lean" for name in ("Pop","Controls","Audit")]
SDK=["Theseus.Syntax","Theseus.Framework.SpatialPlan","Theseus.Framework.Automatic.Mode",
     "Theseus.Applications.ChainCallerRead","Theseus.Applications.ChainAPI","Theseus.Logic.Normal",
     "Theseus.Library.Dynamic.EventWitness","Theseus.Library.Execution"]
FILES=[SELF,views.SELF,GUARD,NEG,AUDIT,HEADER,LIBRARY,*(x.replace(".","/")+".lean" for x in SDK),
       "Theseus/Framework/Spatial.lean","Theseus/Framework/SpatialMode.lean",
       "Theseus/Applications/ChainCallerAction.lean","Theseus/Applications/ChainCallerFinish.lean"]
ORDER=dict(Program=[],Open=["Program"],Link=["Program","Open"],Witness=["Program"],
           Checks=["Program","Open","Link","Witness"])
EDGES=[(0,21,1),(1,0,0),(2,230,8),(3,230,0),(3,2,7)]
SHRINK=(3,230,8)
SAMPLE_COUNT=256
SHAPES=list(range(4))
NODES=20_000_000
CHECKS=["stale-source","changed-declaration","stale-header","unchanged","consumed","noReturn",
        "outputOnlyOnce","reject_alias","reject_wrong_result","staleWord"]
REPORTS=dict(Open=("Campaign",["lendOutput","lendCell","extract","restore","consume","routed","caller"]),
             Link=("Campaign",["header","body","linked","verified","safe"]),
             Witness=("Campaign",["witness","disposal"]),
             Checks=("Campaign",["exactResult",*CHECKS[3:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,shrink=SHRINK,
            checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
            rows=["match","wand"],sampleCount=SAMPLE_COUNT,nodes=NODES,flags=list(FLAGS),
            mechanism="cpp_reserve + Take.rule",layout="push order and pop receiver crossed",
            rule="Campaign.consume",caller="Campaign.caller",link="Campaign.linked",
            safety="Campaign.safe",witness="Campaign.disposal",observation="Campaign.exactResult")
domain,cut=views.domain,views.cut


def oracle(value):
    shape,n,k=domain(value)
    receiver=shape>>1
    first=shape&1
    x,y=n+3,n+4+k
    release=receiver^first
    return dict(domain="disjoint live lists and independent output, successful allocation",
                inputs=[n,x,y],empty_output=n,allowed=[(x,y)[receiver]],
                receiver="ab"[receiver],first="ab"[first],
                inventory=[["acquire",0],["acquire",1],["release",release],["release",1-release]])


def diversity(sample):
    need({x[0] for x in sample}==set(SHAPES) and {x[2] for x in sample}==set(range(9)) and
         {oracle(x)["inventory"][2][1] for x in sample}=={0,1},"guarded receiver diversity")


def client(case):
    """Reuse the event proposition and alias controls only. Simulate pushes and consumption."""
    original=case.library()
    class Guarded(type(original)):
        def scene(self):
            pairs=[("a",self.initial+3),("b",self.initial+4+self.delta)]
            if self.shape%2:
                pairs.reverse()
            return pairs,("b","a") if self.shape>1 else ("a","b")

        @property
        def values(self):
            sequence,(picked,other)=self.scene()
            return [self.initial,dict(sequence)[picked],dict(sequence)[other]]

        def spec(self):
            sequence,(picked,other)=self.scene()
            assigned={}
            events=[]
            for j,(name,val) in enumerate(sequence):
                assigned[name]=(j,val)
                events.append(["acquire",j])
            head,answer=assigned.pop(picked)
            events.append(["release",head])
            events.append(["release",assigned.pop(other)[0]])
            return dict(inventory=events,allowed=[answer])

        def source(self):
            seq,(a,b)=self.scene()
            lines=[f'#include "{HEADER}"',"","int main() {","  IntList a;","  IntList b;",
                   f"  int out = {self.initial};"]
            lines.extend(f"  {name}.push_front({x});" for name,x in seq)
            lines.extend([f"  if ({a}.empty() && {b}.try_pop_front(out)) return 1;",
                          f"  if ((!{a}.empty() && {a}.try_pop_front(out)) || {b}.try_pop_front(out)) return out;",
                          "  return 2;","}",""])
            return "\n".join(lines)
    return Guarded(original.shape,original.initial,original.delta)


def caller(z):
    raw=source(GUARD)
    code=cut(raw,"noncomputable section\n","#print axioms lendOutput")
    need(code.count("set_option theseus.traceSpatial true in\n")==2 and
         code.count("Complete program 39")==2,"changed planner anchors")
    code=code.replace("namespace GuardPop","namespace Campaign").replace("Complete program 39",f"Complete program {z}")
    code=code.replace("theorem client (","theorem caller (").replace("set_option theseus.traceSpatial true in\n","")
    return uses(["Program",*SDK[1:4]])+code+reports(REPORTS["Open"][1])+"end Campaign\nend\n"


def link(z):
    return uses(["Open",*SDK[4:6]])+f"""namespace Campaign
open Theseus Theseus.Logic Theseus.Framework.Automatic Theseus.Library.IntList

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem body : Spec program concrete := Applications.Nodes.implementation header

theorem linked : Complete program {z} := caller body

theorem verified : VerifiedMain program (· = {z}) (fun _ => False) := linked.verified

theorem safe : NormalResult program {z} := verified.normal
"""+reports(REPORTS["Link"][1])+"end Campaign\n"


def audit(c,stale,z):
    guards=cut(source(NEG),"open IntList Applications.Lists\n","#print axioms unchanged")
    counter=cut(source(AUDIT),"private def count (key :","private def arms :")
    log='    logInfo m!"{root} uses {key} {n} times"'
    need(counter.count(log)==1,"tactic occurrence check changed")
    counter=counter.replace(log,"")
    wrong=stale.inventory_proof().split("theorem disposal :")[0]
    need(wrong.startswith("private def ordered :"),"stale event control")
    return uses(["Link","Witness","Lean"])+"""noncomputable section
namespace Campaign
open Theseus Library Framework Framework.Automatic Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

"""+guards+f"""
example : {c.projection()} := disposal

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {z} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ witness⟩

"""+c.controls()["aliased_output"]+c.controls()["wrong_result"]+"""
open Theseus.AllocationTrace
"""+wrong.replace("private def ordered","private def priorOrder")+"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem staleWord : priorOrder (record program 2000 (initial program)) = false := by
  decide +kernel

open Lean
"""+counter+checks()+"""
set_option maxHeartbeats 20000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Open] [`Link,`Witness,`Theseus.Applications.ChainAPI,`Theseus.Applications.ChainCallerRegister,
    `Theseus.Library.IntList.Library,`Theseus.Library.IntList.Client,`Theseus.Library.IntList.Program]
  importBarrier [`Link] [`Witness,`Theseus.Library.IntList.Link]
  importBarrier [`Witness] [`Link,`Open,`Theseus.Applications.ChainAPI,`Theseus.Framework.SpatialPlan]
  uses ``routed [(``Applications.Lists.empty,2),(``consume,1),(``Right.short,2),(``Right.more,1)]
  uses ``restore [(``Take.restore,2)]
  let denied := [`Theseus.Applications.Lists.pop,`Theseus.Library.IntList.Client,
    `Theseus.Library.IntList.Caller,`GuardPop,`GateJoin,``witness,``disposal,``staleWord,
    ``consumed,``outputOnlyOnce,``unchanged,``noReturn,``Theseus.run,``OutcomeOf,``AllocationTrace.record]
  audit "caller" [``caller] (denied ++ [``body,``header,`Theseus.Applications.Nodes])
    [``program,``IntList.Spec,``routed,``lendCell,``lendOutput,``Campaign.extract,``restore,
     ``consume,``Take.rule,``Take.restore,``Take.regroup,``Table.perm,``Frame.update,
     ``Applications.Lists.discharge,``Applications.Lists.empty,``Right.short,``Right.more,
     ``Automatic.Expression.negate,``Automatic.Expression.gate,``Run.branch,``Run.inner]
  audit "provider" [``body] (denied ++ [``caller]) [``header,``Applications.Nodes.implementation]
  audit "complete" [``verified] denied [``caller,``linked,``body,``consume,``Automatic.Complete.verified]
  audit "witness" [``witness,``disposal] [``caller,``body,``VerifiedMain,``Theseus.Logic.wp,``consume]
    [``program,``Library.Execution.completed,``AllocationTrace.record_sound]
  audit "answer" [``exactResult] [``staleWord] [``verified,``witness]
"""+reports(REPORTS["Checks"][1])+"end Campaign\nend\n"


def generate(value):
    lib=library()
    s,n,k=domain(value)
    case=lib.campaign.Case(FAMILY,s,n,k)
    c=client(case)
    m=oracle(value)
    z,=m["allowed"]
    stale=client(lib.campaign.Case(FAMILY,s^2,n,k))
    need(c.spec()=={u:m[u] for u in ("inventory","allowed")} and
         c.spec()["inventory"][-2:]==stale.spec()["inventory"][-2:][::-1] and
         [c.values[2]]==stale.spec()["allowed"]!=c.spec()["allowed"],"ambiguous guarded selection")
    roles=dict(Open=caller(z),Link=link(z),Witness=views.witness(c,z),Checks=audit(c,stale,z))
    need(list(roles)==list(ORDER)[1:],"guarded caller roles")
    for name,text in roles.items():
        if name!="Checks":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"spatial reports")
    return lib.asdict(case),c.source(),roles
