"""Independent two-list consumers over recursive structural descriptions."""
import re
import b1_mode_pure as common
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_views.py"
MODE,FAMILY="views","list"
SEED=122101
HEADER="examples/library/int_list.hpp"
LIBRARY="Theseus/Library/IntList/Library.lean"
STRUCTURAL="tests/framework/views/"
BASE,DESCRIPTION,LINK=[STRUCTURAL+"Chain"+piece+".lean" for piece in ("","Description","Link")]
FLAGS=("--link",HEADER)
LOCAL=(HEADER,)
NATIVE=source(LIBRARY).splitlines()[3:6]
SDK=["Theseus.Syntax","Theseus.Applications.ChainCallerRegister",
     "Theseus.Framework.Segments","Theseus.Applications.ChainPublic","Theseus.Logic.CheckedBatch",
     "Theseus.Framework.RecursiveView","Theseus.Applications.ChainAPI",
     "Theseus.Logic.Normal","Theseus.Library.Dynamic.EventWitness","Theseus.Library.Execution"]
FILES=[SELF,HEADER,LIBRARY,BASE,DESCRIPTION,LINK,*[x.replace(".","/")+".lean" for x in SDK],
       "Theseus/Framework/Structural.lean","Theseus/Applications/ChainTurn.lean",
       "Theseus/Applications/ChainCallerAction.lean","Theseus/Applications/ChainCallerFinish.lean"]
ORDER=dict(Program=[],Open=["Program"],Link=["Program","Open"],Witness=["Program"],
           Checks=["Program","Open","Link","Witness"])
EDGES=[(0,0,0),(1,230,8),(2,1,7),(3,42,0),(0,99,1),(3,230,8)]
SHRINK=(3,230,8)
SAMPLE_COUNT=256
NODES=100_000_000
SHAPES=list(range(4))
CHECKS=["stale-source","changed-declaration","stale-header","reject_alias","reject_wrong_result",
        "backEdge","sharedNode","staleWord"]
REPORTS=dict(Open=("Campaign",["caller"]),
             Link=("Campaign",["header","body","linked","verified","safe"]),
             Witness=("Campaign",["witness","disposal"]),
             Checks=("Campaign",["formed","exactResult",*CHECKS[3:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,
            shapes=SHAPES,shrink=SHRINK,checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),
            reports=REPORTS,bodyClass="assisted",rows=["views"],sampleCount=SAMPLE_COUNT,nodes=NODES,
            flags=list(FLAGS),mechanism="Theseus.Framework.Structural.Nodes.materialize",
            layout="b allocates before a",rule="Theseus.Tests.ChainView.reverseDerived",
            caller="Campaign.caller",link="Campaign.linked",safety="Campaign.safe",
            witness="Campaign.disposal",observation="Campaign.exactResult")


def domain(value):
    need(len(value)==3 and all(type(x) is int for x in value),"list triple")
    s,n,k=value
    need(0<=s<4 and 0<=n<=230 and 0<=k<=8,"outside list")
    return s,n,k


def oracle(value):
    """Address-independent node names in acquisition order, including equal-data cases."""
    s,n,k=domain(value)
    x=2 if s&1 else 1
    popped,retained=(x+1,x) if s&2 else (x,x+1)
    events=[["acquire",0],["acquire",1]]
    if s&1:
        events.extend([["release",1],["acquire",2]])
    events.extend([["acquire",x+1],["release",popped],["release",0],["release",retained]])
    return dict(domain="disjoint lists, distinct output, successful node allocations",
                inputs=[n+j*k for j in range(4)],empty_output=n,inventory=events,
                allowed=[n+(3 if s&2 else 1)*k])


def ordered(old,model):
    """Retain the existing witness renderer with revised acquisition identities."""
    class NewOrder(type(old)):
        def spec(self):
            data=super().spec()
            for row in data["inventory"]:
                if row[0]=="release" and row[1]<2:
                    row[1]=1-row[1]
            return data

        def source(self):
            src=super().source()
            _,x,y,_=self.values
            first=f"  a.push_front({x});\n"
            second=f"  b.push_front({y});\n"
            need(src.count(first+second)==1,"list script changed")
            return src.replace(first+second,second+first)

    case=NewOrder(old.shape,old.initial,old.delta)
    need(case.spec()==model and case.spec()!=old.spec() and case.source()!=old.source(),
         "list model or allocation order disagreement")
    return case


def cut(data,left,right):
    need(data.count(left)==data.count(right)==1 and data.index(left)<data.index(right),
         "missing structural section")
    return data[data.index(left):data.index(right)]


def structural(model):
    """Use the public derivation while excluding both old clients and the old dispatcher."""
    base=source(BASE)
    chain=cut(base,"noncomputable section\n","/-- Reuse the physical layout")
    chain+=cut(base,"theorem acyclic (layout", "theorem client : VerifiedMain")
    local=cut(base,"def one : Node", "#print axioms own_eq")
    # Match the payloads of the two nodes before the first reversal.
    # These concrete roots witness local compatibility, not client reachability.
    _,x,y,z=model["inputs"]
    for a,b in (("⟨1,42⟩",f"⟨1,{z}⟩"),("⟨4,42⟩",f"⟨4,{x}⟩"),("⟨7,9⟩",f"⟨7,{y}⟩")):
        need(local.count(a)==1,"missing node")
        local=local.replace(a,b)
    need(local.count(".num 42")==4,"unexpected stored payloads")
    seq=iter((z,x,z,x))
    local=re.sub(r"\.num 42\b",lambda _:".num "+str(next(seq)),local)
    chain+=local.replace("equalPayloads","twoPayloads")+"end Theseus.Tests.ChainView\nend\n\n"
    desc=cut(source(DESCRIPTION),"noncomputable section\n","#print axioms layout")
    chain+=desc.replace("ChainView.equalPayloads","ChainView.twoPayloads")
    chain+="end Theseus.Tests.ChainDescription\nend\n\n"
    chain+=cut(source(LINK),"noncomputable section\n","theorem client : VerifiedMain")
    chain+="end Theseus.Tests.ChainDescription\nend\n\n"
    need("program" not in chain and "implementation" not in chain,"old structural consumer")
    return chain


def caller(z):
    return uses(["Program",SDK[1]])+f"""namespace Campaign
open Theseus Theseus.Library.IntList Theseus.Framework.Automatic
set_option maxHeartbeats 8000000

theorem caller {{V : View}} (lists : Spec program V) : Complete program {z} := by
  cpp_client
"""+reports(REPORTS["Open"][1])+"end Campaign\n"


def link(model):
    z,=model["allowed"]
    return uses(["Open",*SDK[2:8]])+structural(model)+f"""namespace Campaign
open Theseus Theseus.Logic Theseus.Framework.Automatic Theseus.Library.IntList
open Theseus.Tests.ChainDescription

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem body : Spec program generated := checked header

theorem linked : Complete program {z} := caller body

theorem verified : VerifiedMain program (· = {z}) (fun _ => False) := linked.verified

theorem safe : NormalResult program {z} := verified.normal
"""+reports(REPORTS["Link"][1])+"end Campaign\n"


def witness(client,z):
    return uses(["Program",SDK[8],SDK[9]])+f"""namespace Campaign
open Theseus Theseus.AllocationTrace

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem fixed : run program 2000 (initial program) = some (.normal {z}) :=
  Library.Execution.completed 2000 (by decide +kernel)

theorem witness : OutcomeOf program (.normal {z}) := initial_sound fixed

"""+client.inventory_proof()+reports(REPORTS["Witness"][1])+"end Campaign\n"


def audit(old,client,z):
    wrong=old.inventory_proof().split("theorem disposal :")[0]
    need(wrong.startswith("private def ordered :"),"stale order control changed")
    extra=",``Applications.Lists.clear" if client.reuse else ""
    return uses(["Link","Witness","Lean"])+f"""namespace Campaign
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.Library.IntList

example : {client.projection()} := disposal

theorem formed :
    (ChainDescription.description.segment ChainView.one.loc ChainView.two.loc [ChainView.one]).Valid
      ChainView.pairStore ∧
    (ChainDescription.description.segment ChainView.two.loc .null [ChainView.two]).Valid
      ChainView.pairStore ∧ ChainView.shape.apart [ChainView.one] [ChainView.two] ∧
    ChainView.shape.clear [ChainView.one] .null := ChainDescription.formation

theorem backEdge {{m : Memory}} :
    ¬ (ChainDescription.description.segment ChainView.one.loc ChainView.one.loc
          [ChainView.one,ChainView.two]).Valid m := ChainDescription.backEdgeRejected

theorem sharedNode {{m : Memory}} {{n : Node}} {{b : Addr}} :
    ¬ (ChainDescription.description.segment n.loc b [n,n]).Valid m :=
  ChainDescription.sharedChildRejected

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {z} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ witness⟩

"""+client.controls()["aliased_output"]+client.controls()["wrong_result"]+"""
open Theseus.AllocationTrace
"""+wrong.replace("private def ordered","private def priorOrder")+"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem staleWord : priorOrder (record program 2000 (initial program)) = false := by
  decide +kernel
"""+checks()+"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.IntList.Program,`Theseus.Library.IntList.Link,
    `Theseus.Library.IntList.Client,`Theseus.Library.IntList.Witness,`Theseus.Library.IntList.Implementation,
    `Theseus.Applications.ChainCallerNative,`Theseus.Applications.ChainCallerOpen]
  importBarrier [`Open] (old ++ [`Link,`Witness,`Theseus.Library.IntList.Library,
    `Theseus.Applications.ChainAPI,`Theseus.Applications.ChainPublic,`Theseus.Framework.RecursiveView])
  importBarrier [`Link] (old ++ [`Witness])
  importBarrier [`Witness] [`Open,`Link,`Theseus.Applications.ChainAPI,
    `Theseus.Applications.ChainCallerRegister,`Theseus.Framework.RecursiveView]
  let some (.thmInfo proof) := (← getEnv).checked.get.find? ``linked
    | throwError "missing concrete consumer"
  let t := proof.value.consumeMData
  unless t.getAppFn.equal (mkConst ``caller) && t.getAppNumArgs == 2 &&
      t.appArg!.consumeMData.eta.equal (mkConst ``body) do
    throwError "incorrect structural provider"
  let previous := [`Theseus.Applications.Nodes.reverse,`Theseus.Applications.Nodes.invoke,
    `Theseus.Applications.Nodes.implementation,`Theseus.Library.IntList.invoke_spec,
    `Theseus.Library.IntList.implementation,`Theseus.Library.IntList.complete,
    `Theseus.Library.IntList.Client,`Theseus.Library.IntList.Caller,
    `Campaign.witness,`Campaign.disposal,`Campaign.formed,`Campaign.staleWord,
    `Theseus.Logic.adequacy,`Theseus.run,`Theseus.explore,`Theseus.OutcomeOf,`Theseus.AllocationTrace.record]
  let physical := [``ChainView.reverseDerived,``Applications.Nodes.reversePath,``ChainView.recovered,
    ``ChainView.assemble,``ChainView.turn,``ChainView.finish,``ChainView.moveHead,``ChainView.redirect,
    ``Framework.Segments.Shape.exchange]
  audit "consumer" [``caller] (previous ++ [``body,``header,``ChainDescription.generated])
    [``program,``Spec,``Applications.Lists.pop,``Applications.Lists.push,``Applications.Lists.reverse,
     ``Applications.Lists.discharge"""+extra+"""]
  audit "provider" [``body] (previous ++ [``caller,``verified])
    ([``header,``ChainDescription.checked,``ChainDescription.frame,``ChainDescription.realization,
      ``Framework.Structural.Nodes.materialize,``Framework.Structural.Shape.Valid.preserve] ++ physical)
  audit "linked" [``verified] previous [``linked,``caller,``body,``Framework.Automatic.Complete.verified]
  audit "shape" [``formed] []
    [``Framework.Structural.Nodes.compatible,``Framework.Structural.Nodes.admissible]
  audit "local" [``ChainDescription.reversal] previous [``ChainView.twoPayloads,``ChainView.recovered]
  audit "witness" [``witness,``disposal] [``caller,``body,``VerifiedMain,``wp]
    [``program,``Library.Execution.completed,``AllocationTrace.Projection,``AllocationTrace.record_sound]
  audit "observation" [``exactResult] [``staleWord] [``witness,``verified]
"""+reports(REPORTS["Checks"][1])+"end Campaign\n"


def generate(value):
    lib=library()
    case=lib.campaign.Case(FAMILY,*domain(value))
    model=oracle(value)
    old=case.library()
    client=ordered(old,model)
    z,=model["allowed"]
    roles=dict(Open=caller(z),Link=link(model),Witness=witness(client,z),Checks=audit(old,client,z))
    need(list(roles)==list(ORDER)[1:],"view proof roles")
    for name,text in roles.items():
        if name!="Checks":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"view outputs")
    return lib.asdict(case),client.source(),roles


def diversity(sample):
    rows=[oracle(row) for row in sample]
    need({x[0] for x in sample}==set(SHAPES) and {x[2] for x in sample}==set(range(9)) and
         {len(set(x["inputs"])) for x in rows}=={1,4} and
         len({str(x["inventory"]) for x in rows})==4,"missing two-list coverage")
