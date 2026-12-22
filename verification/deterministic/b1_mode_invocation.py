"""Generated shared-buffer callers. Rebuild and install a selected push in each case."""
import json
import re

import b1_mode_pure as common
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_invocation.py"
MODE,FAMILY="invocation","queue"
SEED=122112
HEADER="examples/library/queue.hpp"
LIBRARY="Theseus/Library/Queue/Library.lean"
VIEW="tests/framework/invoke/CircularView.lean"
FLAGS=("--link",HEADER)
LOCAL=(HEADER,)
NATIVE=source(LIBRARY).splitlines()[3:6]
SDK=["Theseus.Syntax","Theseus.Framework.Invoke","Theseus.Applications.QueuePublic",
     "Theseus.Library.Queue.Library","Theseus.Framework.InvokeStore",
     "Theseus.Library.Queue.Mutation","Theseus.Library.QueueArithmetic",
     "Theseus.Framework.InvokeInstall","Theseus.Applications.QueueAPI",
     "Theseus.Library.Execution"]
FILES=[SELF,HEADER,LIBRARY,VIEW,"tests/framework/invoke/One.lean",
       *[n.replace(".","/")+".lean" for n in SDK if n!="Theseus.Library.Queue.Library"],
       "Theseus/Framework/BorrowedMode.lean","Theseus/Applications/QueueTransitions.lean",
       "Theseus/Applications/QueueEnd.lean"]
ORDER=dict(Program=[],Use=["Program"],Linked=["Program","Use"],Witness=["Program"],
           Audit=["Program","Use","Linked","Witness"])
EDGES=[(0,0,1),(7,240,1),(17,20,4),(31,0,4),(64,240,3),(86,0,4),(187,42,4),(191,240,4)]
SAMPLE_COUNT=4096
NODES=10_000_000
SHAPES=list(range(192))
SHRINK=(191,240,4)
CHECKS=["stale-source","changed-declaration","stale-header","wrongResult","wrongKey",
        "missingProviders","staleSelection"]
CREATE=["caller","selected","body","linked","lookup","witness"]
CLOSE=["installed","verified","safe","outcome"]
PROVIDERS=["Theseus.Applications.Bounded."+name for name in ("construct","pop","size","destroy")]
REPORTS=dict(Use=("Campaign",["Job."+name for name in CREATE if name!="selected"]),
             Linked=("Campaign",["Job."+name for name in CLOSE]),
             Witness=("Campaign",["observed"]),
             Audit=("Campaign",["exactResult",*CHECKS[3:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,
            shapes=SHAPES,shrink=SHRINK,checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),
            reports=REPORTS,bodyClass="assisted",rows=["invoke"],sampleCount=SAMPLE_COUNT,nodes=NODES,
            flags=list(FLAGS),mechanism="cpp_invoke + cpp_install",
            layout="one required push followed by the generated script",providers=PROVIDERS,
            caller="Campaign.Job.caller",rule="Campaign.Job.body",link="Campaign.Job.verified",
            safety="Campaign.Job.safe",witness="Campaign.observed",observation="Campaign.exactResult")


def domain(value):
    need(len(value)==3 and all(type(x) is int for x in value),"queue triple")
    s,n,k=value
    need(0<=s<192 and 0<=n<=240 and 1<=k<=4,"outside Queue")
    return s,n,k


def oracle(value):
    """Calculate a FIFO trace independently of the circular storage used by the emitter."""
    s,n,k=domain(value)
    capacity=s//64+1
    cells,out,operations=[],n,[]
    for i in range(k+1):
        item=n+5 if i==0 else n+i if s & (2<<i) else None
        if item is None:
            accepted=bool(cells)
            if accepted:
                out=cells.pop(0)
        else:
            accepted=len(cells)<capacity
            if accepted:
                cells.append(item)
        operations.append(dict(push=item,accepted=accepted,out=out,post=cells.copy()))
    return dict(inputs=[n],domain="positive capacity, distinct receiver, array and output",
                capacity=capacity,out_first=bool(s&1),operations=operations,observe_size=bool(s&2),
                allowed=[len(cells) if s&2 else out])


def client(queue,model):
    """Use the public generator's operation choices. Recalculate every result after priming."""
    n,c=queue.initial,queue.capacity
    data=[None]*c
    head,count,out=0,0,n
    owner=f"  IntQueue q(data, {c});"
    output=f"  int out = {n};"
    layout=[output,owner] if queue.first else [owner,output]
    lines=[f'#include "{HEADER}"','','int main() {',f'  int data[{c}] = {{}};',*layout]
    choices=[n+5]+[op["push"] for op in queue.spec()["operations"]]
    for i,(item,row) in enumerate(zip(choices,model["operations"],strict=True),1):
        if item is None:
            ok=count>0
            if ok:
                out=data[head]
                head=(head+1)%c
                count-=1
            expr=f"q.try_pop(out) || out != {out}"
        else:
            ok=count<c
            if ok:
                data[(head+count)%c]=item
                count+=1
            expr=f"q.try_push({item})"
        need(row==dict(push=item,accepted=ok,out=out,post=[data[(head+j)%c] for j in range(count)]),
             "circular model mismatch")
        lines.append(f"  if ({'!' if ok else ''}{expr}) return {i};")
    need(model["allowed"]==[count if queue.observe_size else out] and queue.first==model["out_first"] and
         c==model["capacity"] and queue.observe_size==model["observe_size"],"queue layout mismatch")
    return "\n".join([*lines,"  return "+("q.size();" if queue.observe_size else "out;"),"}",""])


def prefix(module):
    """Exact invocation and sibling diagnostics before the usual assumption reports."""
    if module not in ("Use","Linked"):
        return ""
    first=module=="Use"
    label="Campaign.Job"
    row=dict(schema="theseus.invoke/1",root=label,install="required" if first else "closed",
             declarations=[label+"."+n for n in (CREATE if first else CLOSE)])
    if first:
        row.update(fuel=1200,proof="checked",replay="leanchecker -v")
    return "".join(json.dumps(t,sort_keys=True,separators=(",",":"))+"\n"
                   for t in ([row] if first else [PROVIDERS,row]))


def use(answer):
    model=source(VIEW)
    for n in SDK[4:7]:
        line="import "+n+"\n"
        need(model.startswith(line),"unexpected representation import")
        model=model.removeprefix(line)
    need(model.endswith("end InvokeCases\n") and not re.search("^import ",model,re.M),
         "unclosed representation")
    return uses(["Program",*SDK[1:7]])+model+"""end

namespace Campaign
open Theseus.Library.Queue Theseus.Logic.Indexed

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_invoke Job (library, program, pushName, 1200, InvokeCases.circular) :
  (fun p => PushWith Certified p concrete) => """+str(answer)+" under Spec\n"+reports(REPORTS["Use"][1])+"end Campaign\n"


def linked(answer):
    return uses(["Use",SDK[7],SDK[8]])+f"""namespace Campaign
open Theseus.Library.Queue

cpp_install Job (program, {answer}) : CertifiedSpec program concrete from
  [Theseus.Applications.QueueAPI, Theseus.Applications.QueueTransitions,
   Theseus.Applications.QueueEnd] via CertifiedSpec.sequential
"""+reports(REPORTS["Linked"][1])+"end Campaign\n"


def witness(answer):
    return uses(["Program",SDK[9]])+f"""namespace Campaign
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem observed : OutcomeOf program (.normal {answer}) :=
  initial_sound (Library.Execution.completed 1200 (by decide +kernel))
"""+reports(REPORTS["Witness"][1])+"end Campaign\n"


def audit(model):
    answer,=model["allowed"]
    required=""
    if any(d["push"] is None for d in model["operations"]):
        required+=",``Framework.Borrowed.Effect.output"
    if model["observe_size"]:
        required+=",``Framework.Borrowed.Effect.observe"
    return uses(["Linked","Witness","Lean"])+f"""namespace Campaign
open Lean Theseus Theseus.Logic Theseus.Library.Queue
set_option maxRecDepth 32768

example : ∀ {{V}}, Spec program V → VerifiedMain program (· = {answer}) (fun _ => False) := Job.caller
example : ∀ {{p}}, Header.Linked library p → PushWith Indexed.Certified p concrete := Job.body
example : Header.Linked library program := Job.linked
example : program.funcs.find? (·.name == pushName) =
    some (Framework.Definition.fn Job.selected) := Job.lookup
example : OutcomeOf program (.normal {answer}) := Job.witness
example : CertifiedSpec program concrete := Job.installed
example : VerifiedMain program (· = {answer}) (fun _ => False) := Job.verified
example : NormalResult program {answer} := Job.safe
example : ∀ o, OutcomeOf program o ↔ o = .normal {answer} := Job.outcome

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨VerifiedMain.only Job.verified, fun eq => eq.symm ▸ observed⟩

theorem wrongResult : ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro claim
  have bad : Outcome.normal {answer} = .normal {answer+1} := VerifiedMain.only claim observed
  cases bad

theorem wrongKey : Job.selected.key ≠ popName := by
  change pushName ≠ popName
  decide

theorem missingProviders : CertifiedSpec program concrete := by
  fail_if_success cpp_supply Job.body in program using Job.linked from
    [Theseus.Applications.QueueAPI,Theseus.Applications.QueueTransitions]
  exact Job.installed

theorem staleSelection {{q : Program}} (h : Header.Linked library q) :
    PushWith Indexed.Certified q concrete := by
  let other := cpp_select% (Framework.definition library popName)
  fail_if_success cpp_invoke_body other using h with InvokeCases.circular
  exact Job.body h
"""+checks()+"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.Queue.A,`Theseus.Library.Queue.B,`Theseus.Library.Queue.Link,
    `Theseus.Library.Queue.Implementation,`Theseus.Applications.QueueCallerResults]
  importBarrier [`Use] (old ++ [`Linked,`Witness,`Theseus.Applications.QueueAPI,
    `Theseus.Applications.QueueTransitions,`Theseus.Applications.QueueEnd])
  importBarrier [`Linked] (old ++ [`Witness])
  importBarrier [`Witness] [`Use,`Linked,`Theseus.Applications.QueueAPI,
    `Theseus.Framework.Invoke,`Theseus.Library.Queue.Library]
  let some (.thmInfo proof) := (← getEnv).checked.get.find? ``Job.verified
    | throwError "missing verified invocation"
  let t := proof.value.consumeMData
  let pkg := t.appArg!.consumeMData
  unless t.getAppFn.equal (mkConst ``Job.caller) && t.getAppNumArgs == 2 &&
      pkg.isAppOf ``CertifiedSpec.sequential && pkg.appArg!.consumeMData.equal (mkConst ``Job.installed) do
    throwError "wrong invocation spine"
  let previous := [`Theseus.Applications.Bounded.implementation,`Theseus.Applications.Bounded.certified,
    `Theseus.Applications.Bounded.push,`Theseus.Applications.Bounded.full,`Theseus.Applications.Bounded.accept,
    `Theseus.Applications.Bounded.callerA,`Theseus.Library.Queue.implementation,`Campaign.staleSelection,
    `Campaign.missingProviders,`Campaign.wrongResult,`Campaign.wrongKey]
  let observedProof := [`Theseus.run,`Theseus.explore,`Theseus.Library.Execution.witness,
    ``Job.witness,``observed,``OutcomeOf]
  let ban := previous ++ observedProof
  audit "open" [``Job.caller] (ban ++ [``Job.body,``concrete,``InvokeCases.circular])
    [``program,``Spec,``Framework.Borrowed.verify,``Framework.Borrowed.Effect.pass,
     ``Applications.Bounded.expose"""+required+"""]
  audit "push" [``Job.body] (ban ++ [``program,``Job.caller])
    [``InvokeCases.circular,``Framework.Invoke.Store.check]
  audit "installed" [``Job.installed] ban
    [``Job.linked,``Job.body,``Applications.Bounded.construct,``Applications.Bounded.pop,
     ``Applications.Bounded.size,``Applications.Bounded.destroy]
  audit "verified" [``Job.safe] ban
    [``Job.verified,``Job.caller,``Job.installed,``adequacy]
  audit "link" [``Job.lookup] (ban ++ [``Job.body,``Job.caller])
    [``Header.Linked,``Job.selected,``Job.linked]
  audit "separate witness" [``observed] [``Job.caller,``Job.body,``VerifiedMain,``Job.witness]
    [``program,``Library.Execution.completed]
  audit "supplied witness" [``Job.witness] [``Job.caller,``Job.body,``VerifiedMain,``observed]
    [``program,``Library.Execution.witness]
  audit "result" [``Job.outcome,``exactResult] previous [``Job.verified,``Job.witness,``observed]
  let caught ← try
    audit "deliberate provider leak" [``Job.verified] [``Job.installed] []
    pure false
  catch e =>
    pure ((← e.toMessageData.toString).contains "depends on Campaign.Job.installed")
  unless caught do throwError "failed to reject closed proof as open caller"
"""+reports(REPORTS["Audit"][1])+"end Campaign\n"


def generate(value):
    lib=library()
    case=lib.campaign.Case(FAMILY,*domain(value))
    model=oracle(value)
    src=client(case.library(),model)
    answer,=model["allowed"]
    roles=dict(Use=use(answer),Linked=linked(answer),Witness=witness(answer),Audit=audit(model))
    need(list(roles)==list(ORDER)[1:],"invocation roles")
    for name,text in roles.items():
        if name!="Audit":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"invocation outputs")
    return lib.asdict(case),src,roles


def diversity(sample):
    rows=[oracle(row) for row in sample]
    layouts={(x["capacity"],x["out_first"],x["observe_size"]) for x in rows}
    transitions={(op["push"] is None,op["accepted"]) for x in rows for op in x["operations"][1:]}
    need(len(layouts)==12 and len(transitions)==4 and
         {len(x["operations"]) for x in rows}=={2,3,4,5},"missing queue coverage")
