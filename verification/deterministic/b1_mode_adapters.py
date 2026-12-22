"""Assemble five queue laws under a structural view. Check two open consumer proofs."""
import re
import b1_mode_invocation as queue
import b1_mode_pure as common
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_adapters.py"
MODE,FAMILY="adapters","queue"
SEED=122103
HEADER,LIBRARY=queue.HEADER,queue.LIBRARY
LOCAL,FLAGS,NATIVE=queue.LOCAL,queue.FLAGS,queue.NATIVE
DESCR="tests/framework/views/QueueDescription.lean"
SELECT=common.BASE+"b1_adapter.py"
SDK=["Theseus.Syntax","Theseus.Applications.QueuePublic","Theseus.Library.Queue.ClientStart",
     "Theseus.Framework.Structural","Theseus.Framework.Wrapped","Theseus.Applications.QueueAPI",
     "Theseus.Logic.Normal","Theseus.Library.Execution"]
FILES=[SELF,queue.SELF,HEADER,LIBRARY,DESCR,SELECT,*(x.replace(".","/")+".lean" for x in SDK),
       "Theseus/Framework/BorrowedMode.lean","Theseus/Applications/QueueTransitions.lean",
       "Theseus/Applications/QueueEnd.lean","Theseus/Library/Queue/Contract.lean",
       "Theseus/Library/Queue/ClientScript.lean","Theseus/Library/Queue/ClientSyntax.lean"]
ORDER=dict(Program=[],Use=["Program"],Linked=["Program","Use"],Witness=["Program"],
           Audit=["Program","Use","Linked","Witness"])
EDGES=[(0,11,1),(7,0,4),(9,27,3),(191,240,4),(64,0,2),(148,42,4),(86,9,4)]
SAMPLE_COUNT=4096
NODES=20_000_000
SHAPES=list(range(192))
SHRINK=(191,240,4)
METHODS=["construct","push","pop","size","destroy"]
CHECKS=["stale-source","changed-declaration","stale-header","selection","lostFrame","wrongCharge",
        "reject_wrong_fifo_result","reject_changed_receiver"]
REPORTS=dict(Use=("Campaign",["admissible","inhabited","entry","scripted","caller"]),
             Linked=("Campaign",["build","header","bundle","body","verified","independent","safe"]),
             Witness=("Campaign",["observed"]),
             Audit=("Campaign",["exactResult","scriptResult",*CHECKS[3:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,shrink=SHRINK,
            checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
            rows=["adapter"],sampleCount=SAMPLE_COUNT,nodes=NODES,flags=list(FLAGS),
            mechanism="structural Queue view with local adapter_pick",methods=METHODS,
            layout="empty failure then successful push then generated script",rule="Campaign.build",
            caller="Campaign.caller",alternative="Campaign.scripted",link="Campaign.verified",
            safety="Campaign.safe",witness="Campaign.observed",observation="Campaign.exactResult")
domain=queue.domain


def oracle(value):
    s,n,k=domain(value)
    cap=1+s//64
    ops=[None,n+5]+[n+i+1 if s&(4<<i) else None for i in range(k)]
    pending,out,work=[],n,[]
    for x in ops:
        if x is not None:
            ok=len(pending)<cap
            if ok:
                pending.append(x)
        else:
            ok=bool(pending)
            if ok:
                out=pending.pop(0)
        work.append(dict(push=x,accepted=ok,out=out,post=pending.copy()))
    return dict(capacity=cap,domain="positive capacity and distinct array, object and output",
                inputs=[n],out_first=bool(s&1),operations=work,observe_size=bool(s&2),
                allowed=[len(pending) if s&2 else out])


def client(case,model):
    """Implement the test script with indexed storage independently of the FIFO model."""
    obj=case.library()
    class Paired(type(obj)):
        def spec(self):
            n=self.initial
            inputs=[None,n+5]
            for i in range(self.length):
                inputs.append(n+i+1 if (self.shape>>(2+i))%2 else None)
            output,head,count=n,0,0
            cells=[0]*self.capacity
            ops=[]
            for x in inputs:
                if x is None:
                    accepted=count>0
                    if accepted:
                        output=cells[head]
                        head=(head+1)%self.capacity
                        count-=1
                else:
                    accepted=count!=self.capacity
                    if accepted:
                        cells[(head+count)%self.capacity]=x
                        count+=1
                post=[cells[(head+i)%self.capacity] for i in range(count)]
                ops.append(dict(push=x,accepted=accepted,out=output,post=post))
            return dict(capacity=self.capacity,inputs=[n],out_first=self.first,operations=ops,
                        observe_size=self.observe_size,allowed=[count if self.observe_size else output])
    c=Paired(obj.shape,obj.initial,obj.length)
    need(c.spec()=={k:v for k,v in model.items() if k!="domain"},"different FIFO judgments")
    return c


def diversity(sample):
    data=[oracle(v) for v in sample]
    layouts={(m["capacity"],m["out_first"],m["observe_size"]) for m in data}
    events={(a["push"] is None,a["accepted"]) for m in data for a in m["operations"][2:]}
    need(len(layouts)==12 and len(events)==4 and {len(m["operations"]) for m in data}=={3,4,5,6},
         "missing adapter script transition")


def use(c,z):
    public=c.open_client("")
    token="def result : Return := ."+("size" if c.observe_size else "out")+" "
    old=token+str(c.length+7)+"\n"
    need(public.count(old)==1 and public.count("theorem caller ")==1 and
         public.count("end Campaign")==1,"unknown public script")
    public=public.replace(old,token+str(c.length+9)+"\n").replace("theorem caller ","theorem scripted ")
    public=public.replace("end Campaign","")
    return uses(["Program",SDK[1]])+public+f"""
theorem caller {{V : View}} (spec : Spec program V) :
    VerifiedMain program (· = {z}) (fun _ => False) := by
  cpp_client
"""+reports(REPORTS["Use"][1])+"end Campaign\n"


def laws():
    raw=source(DESCR)
    head="noncomputable section\nnamespace Theseus.Tests.QueueDescription\n"
    stop="theorem checked (link :"
    need(raw.count(head)==1 and raw.count(stop)==1,"layout projection")
    layout=raw[raw.index(head):raw.index(stop)]+"end Theseus.Tests.QueueDescription\nend\n\n"
    pick=source(SELECT)
    opening='PICK = """import Lean\n'
    ending='\nend AdapterPick\n"""'
    need(pick.count(opening)==pick.count(ending)==1,"selector projection")
    local=pick.split(opening,1)[1].split(ending,1)[0]+"\nend AdapterPick\n\n"
    need("getFVarId" in local and "isDefEq" in local and "goal.assign" in local and
         "program" not in layout and "callerA" not in layout,"adapter isolation")
    return local+layout


def linked(z):
    return uses(["Use",*SDK[3:7],"Lean"])+laws()+"""namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Queue Theseus.Tests.QueueDescription
open AdapterPick

theorem build {p : Program} (link : Header.Linked library p) : CertifiedSpec p generated := by
  rw [generatedEq]
  have law0 := Applications.Bounded.construct link
  have law1 := Applications.Bounded.push link
  have law3 := Applications.Bounded.size link
  have law2 := Applications.Bounded.pop link
  have law4 := Applications.Bounded.destroy p
  constructor <;> adapter_pick pick [law4,law3,law2,law1,law0]

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem bundle : CertifiedSpec program generated := build header

theorem body : Spec program generated := bundle.sequential

"""+f"""theorem verified : VerifiedMain program (· = {z}) (fun _ => False) := caller body

theorem independent : VerifiedMain program (· = {z}) (fun _ => False) := scripted body

theorem safe : NormalResult program {z} := verified.normal
"""+reports(REPORTS["Linked"][1])+"end Campaign\n"


def prefix(role):
    if role!="Audit":
        return ""
    return ("adapter missing Theseus.Library.Queue.ConstructWith 0\n"
            "adapter ambiguous Theseus.Library.Queue.ConstructWith 2\n")


def audit(c,z):
    extra=",``Framework.Borrowed.Effect.observe" if c.observe_size else ""
    return (uses(["Linked","Witness","Lean"])+"""noncomputable section
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Queue AdapterPick Iris Iris.BI
local bi (IProp CppGF)

theorem selection {p : Program} {V : View} (ops : CertifiedSpec p V) : CertifiedSpec p V := by
  have law0 := ops.construct
  have law1 := ops.push
  have law2 := ops.pop
  have law3 := ops.size
  have law4 := ops.destroy
  constructor
  · have alternate := ops.construct
    fail_if_success adapter_pick pick [law4,law3,law2,law1]
    adapter_pick missing [law4,law3,law2,law1]
    fail_if_success adapter_pick pick [law4,law3,law2,law1,law0,alternate]
    adapter_pick ambiguous [law4,law3,law2,law1,law0,alternate]
    adapter_pick pick [law4,law3,law2,law1,law0]
  all_goals adapter_pick pick [law4,law3,law2,law1,law0]

section
variable {V : View} {s : Site} {g n : Nat} {xs : List Int}
  {γ : GName} {m out : Memory} {e : Exit} {word : Word}

theorem lostFrame (j : Nat) (live : j < m.blocks.size)
    (changed : out.blocks[j]? ≠ m.blocks[j]?) :
    (V.obj s g n).result γ m xs (.num xs.length) 1 (fun _ => False) unitR e out word ⊢ False := by
  unfold Theseus.Logic.Indexed.View.result
  iintro ⟨%facts,H⟩
  have eff := facts.2.2.2
  exact False.elim (changed (eff.same j live (fun h => h)))

theorem wrongCharge (wrong : out.blocks.size ≠ m.blocks.size + 1) :
    (V.obj s g n).result γ m xs (.num xs.length) 1 (fun _ => False) unitR e out word ⊢ False := by
  unfold Theseus.Logic.Indexed.View.result
  iintro ⟨%facts,H⟩
  exact False.elim (wrong facts.2.2.2.size)
end

"""+f"""theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {z} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ observed⟩

theorem scriptResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {z} :=
  ⟨VerifiedMain.only independent, fun eq => eq.symm ▸ observed⟩

"""+c.controls()["wrong_fifo_result"].replace("bad.only witness","bad.only observed").replace("wrong.only witness","wrong.only observed")+c.controls()["changed_receiver"]+"""
open Lean
"""+checks()+"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.Queue.A,`Theseus.Library.Queue.B,`Theseus.Library.Queue.Link,
    `Theseus.Library.Queue.Implementation,`Theseus.Applications.QueueCallerResults]
  importBarrier [`Use] (old ++ [`Linked,`Witness,`Theseus.Framework.Wrapped,`Theseus.Library.Queue.Library,
    `Theseus.Applications.QueueAPI,`Theseus.Applications.QueueTransitions,`Theseus.Applications.QueueEnd])
  importBarrier [`Linked] (old ++ [`Witness])
  importBarrier [`Witness] [`Use,`Linked,`Theseus.Applications.QueueAPI,`Theseus.Library.Queue.Library]
  for (root,call) in [(``verified,``caller),(``independent,``scripted)] do
    let some (.thmInfo proof) := (← getEnv).checked.get.find? root
      | throwError "missing client proof {root}"
    let t := proof.value.consumeMData
    unless t.getAppFn.equal (mkConst call) && t.getAppNumArgs == 2 &&
        t.appArg!.consumeMData.eta.equal (mkConst ``body) do throwError "substituted client {root}"
  let denied := [`Theseus.Library.Queue.implementation,`Theseus.Library.Queue.certified,
    ``Applications.Bounded.implementation,``Applications.Bounded.certified,
    `Theseus.Applications.Bounded.callerA,`Theseus.Applications.Bounded.callerB,
    ``selection,``lostFrame,``wrongCharge,``observed,``reject_wrong_fifo_result,
    ``reject_changed_receiver,``Theseus.run,``OutcomeOf]
  let privateAPI := [``body,``build,``concrete,`Theseus.Tests.QueueDescription]
  audit "plan" [``caller] (denied ++ privateAPI ++ [``scripted,``entry,``Client.verify])
    [``program,``Framework.Borrowed.verify,``Applications.Bounded.expose,
     ``Framework.Borrowed.Effect.pass,``Framework.Borrowed.Effect.output"""+extra+"""]
  audit "script" [``scripted] (denied ++ privateAPI ++ [``caller,``Framework.Borrowed.verify])
    [``program,``entry,``admissible,``Client.verify]
  audit "assembled" [``build] (denied ++ [``caller,``scripted,``program])
    [``Applications.Bounded.construct,``Applications.Bounded.push,``Applications.Bounded.pop,
     ``Applications.Bounded.size,``Applications.Bounded.destroy,``Tests.QueueDescription.generatedEq,
     ``Tests.QueueDescription.agrees,``Framework.Wrapped.representation_eq]
  audit "linked" [``body] (denied ++ [``caller,``scripted])
    [``bundle,``header,``build,``CertifiedSpec.sequential]
  audit "caller link" [``safe] (denied ++ [``scripted]) [``body,``verified,``caller,``adequacy]
  audit "script link" [``independent] (denied ++ [``caller]) [``body,``scripted]
  audit "witness" [``observed] [``caller,``scripted,``VerifiedMain,``body] [``program,``Library.Execution.completed]
  audit "observation" [``exactResult,``scriptResult] [] [``independent,``verified,``observed]
  let rejected ← try
    audit "deliberate private dependency" [``verified] [``body] []
    pure false
  catch e =>
    pure ((← e.toMessageData.toString).contains "depends on Campaign.body")
  unless rejected do throwError "closed proof accepted as abstract"
"""+reports(REPORTS["Audit"][1])+"end Campaign\nend\n")


def generate(value):
    lib=library()
    case=lib.campaign.Case(FAMILY,*domain(value))
    model=oracle(value)
    c=client(case,model)
    z,=model["allowed"]
    roles=dict(Use=use(c,z),Linked=linked(z),Witness=queue.witness(z),Audit=audit(c,z))
    need(list(roles)==list(ORDER)[1:],"wrong adapter roles")
    for name,text in roles.items():
        if name!="Audit":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"adapter reports")
    return lib.asdict(case),c.source(),roles
