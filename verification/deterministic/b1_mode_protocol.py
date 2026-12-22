"""Protocol projections at newly generated protected Queue client programs."""
import re
import b1_mode_pure as common
from b1_mode_search import checks, reports, source, uses

SELF=common.BASE+"b1_mode_protocol.py"
need,library=common.need,common.library
MODE,FAMILY="protocol","fifo"
SEED=122110
HEADER="examples/library/queue.hpp"
RUNTIME="examples/library/parallel_runtime.cpp"
LIBRARY="Theseus/Library/Concurrent/Program.lean"
OPEN="tests/framework/protocol/ProtocolOpen.lean"
CONTROL="tests/framework/protocol/ProtocolControls.lean"
RUN="Theseus/Library/Concurrent/FifoRun.lean"
LOCAL=(HEADER,)
NATIVE=source(LIBRARY).splitlines()[3:6]
SYMBOLS=("_Z10lock_mutexv","_Z12unlock_mutexv","_Z11start_firstR8IntQueueRi",
         "_Z12start_secondR8IntQueueRi","_Z10join_firstv","_Z11join_secondv")
FLAGS=("--link",HEADER,*(a for sym in SYMBOLS for a in ("--external",sym)))
SHAPES=list(range(84))
SHRINK=(83,80,3)
EDGES=[(0,0,1),(1,1,1),(0,2,3),(1,0,1),(41,20,2),(83,20,3),(5,5,1),(20,20,2)]
SAMPLE_COUNT=1024
ORDER=dict(Program=[],FifoContract=[],FifoOpen=["Program","FifoContract"],
           FifoUse=["Program","FifoContract","FifoOpen"],
           Link=["Program","FifoContract","FifoOpen","FifoUse"],
           Witness=["Program","FifoContract","FifoOpen"],
           Audit=["Program","FifoContract","FifoOpen","FifoUse","Link","Witness"])
SDK=["Theseus.Syntax","Theseus.Framework.Client","Theseus.Framework.SelectionMode",
     "Theseus.Library.Concurrent.FifoExtract","Theseus.Framework.ProtocolSafety",
     "Theseus.Framework.ProtocolTotals","Theseus.Library.Concurrent.FifoClient",
     "Theseus.Library.Concurrent.Adequacy","Theseus.Library.Concurrent.FifoCleanup",
     "Theseus.Library.Concurrent.ScheduleWorkers","Theseus.Applications.QueueAPI"]
FILES=[SELF,HEADER,LIBRARY,OPEN,CONTROL,RUN,RUNTIME,"examples/library/parallel.cpp",
       "fuzz/FifoContract.lean","fuzz/FifoOpen.lean","Theseus/Frontend/Header.lean",
       *("Theseus/Framework/Protocol"+s+".lean" for s in
         ("Safety","Totals","Step","Replay","Loan","Identity","Charge","Counters")),
       "Theseus/Applications/QueueAPI.lean","Theseus/Library/Concurrent/ScheduleWorkers.lean"]
CHECKS=["stale-source","changed-declaration","stale-header","wrong_size","aliased_output",
        "noDuplicate","noSplice","noLostCharge","noReturnCharge","otherLocked","preserveOuter"]
REPORTS={
    "FifoContract":("QueueWorkers",["valid","Checked.admissible","Checked.prove"]),
    "FifoUse":("Campaign",["entry","admissible","room","inhabited","caller"]),
    "Link":("Campaign",["header","implementation","plan","verified","safe","total",
                        "linearized","finished","cleaned","observed"]),
    "Witness":("Campaign",["witness"]),
    "Audit":("Campaign",["cut","charged","actualCost",*CHECKS[3:]])
}
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,
            shrink=SHRINK,checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,
            bodyClass="assisted",rows=["prefix","protected"],flags=list(FLAGS),
            sampleCount=SAMPLE_COUNT,mechanism="Theseus.Framework.Protocol.Plan.all",
            rule="Campaign.plan",caller="Campaign.caller",link="Campaign.verified",safety="Campaign.safe",
            witness="Campaign.witness",observation="Campaign.total",runtime=RUNTIME,
            runner="Schedules.lean",coverage="each attainable size plus exhaustive visibility at one call per worker")


def domain(value):
    need(len(value)==3 and all(type(i) is int for i in value),"FIFO coordinates")
    a,b,n=value
    need(0<=a<84 and 0<=b<84 and 1<=n<=3,"out of script range")
    return a,b,n


def word(i):
    size=1 if i<4 else 2 if i<20 else 3
    i-=(0,4,20)[size-1]
    return [(i>>(2*j))&3 for j in range(size)]


def oracle(value):
    """Enumerate serializations by consuming one operation at either head."""
    a,b,n=domain(value)
    data=[word(a),word(b)]
    def explore(xs,ys,queue):
        if not xs and not ys:
            return {len(queue)}
        result=set()
        for left in (True,False):
            ops=xs if left else ys
            if not ops:
                continue
            x=ops[0]
            after=(queue+[x])[:n] if x else queue[1:]
            result.update(explore(xs[1:] if left else xs,ys if left else ys[1:],after))
        return result
    return dict(inputs=data,capacity=n,allowed=sorted(explore(*data,[])),
                slots=sum(2 if x else 1 for xs in data for x in xs),calls=sum(map(len,data)))


def shrink(children):
    def kind(row):
        return tuple(bool(word(i)[0]) for i in row[:2])
    need(children and all(kind(x)==kind(SHRINK) and sum(x)<sum(SHRINK) for x in children)
         and (SHRINK[0]%4,SHRINK[1]%4,SHRINK[2]) in children,"changed initial worker operation")


def diversity(sample):
    for col in (0,1):
        words=[word(x[col]) for x in sample]
        need(set(map(len,words))=={1,2,3} and set(y for xs in words for y in xs)==set(range(4)),
             "missing worker shape")
    need({x[2] for x in sample}=={1,2,3} and any(len(oracle(x)["allowed"])>1 for x in sample),
         "missing capacity or competing order")


def cut(text,left,right):
    need(text.count(left)==1 and text.count(right)==1 and text.index(left)<text.index(right),
         "unexpected source slice")
    return text[text.index(left):text.index(right)]


def use():
    basis=source(OPEN)
    method=cut(basis,"namespace QueueCheck\n","theorem client {p : Program} {cfg")
    return uses(["FifoOpen",SDK[4],SDK[6]])+"""noncomputable section
namespace Campaign
open Theseus Framework Library Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

"""+method+"""end QueueCheck

theorem caller {V : Queue.View} (spec : Queue.CertifiedSpec program V) :
    Protocol.Plan program (FIFO.source cfg ops) (FIFO.model cfg.n)
      (FIFO.resources cfg V) (FIFO.Result cfg.n) QueueCheck.rate := by
  have core : job.Correct V := by cpp_client
  exact ⟨core,QueueCheck.method (cfg := cfg) spec,
    by intro op _; cases op <;> simp [QueueCheck.rate,FIFO.model]⟩
"""+reports(REPORTS["FifoUse"][1])+"end Campaign\n"


def link(template):
    proof=cut(template,"theorem linearized ","def checked :")
    return uses(["FifoUse",SDK[5],SDK[7],SDK[8],SDK[10]])+"""namespace Campaign
open Theseus Framework Library Library.Concurrent

theorem header : Header.Linked Queue.library program := by
  constructor <;> first | rfl | decide

theorem implementation : Queue.CertifiedSpec program Queue.concrete :=
  Applications.Bounded.certified header

theorem plan :
    Protocol.Plan program (FIFO.source cfg ops) (FIFO.model cfg.n)
      (FIFO.resources cfg Queue.concrete) (FIFO.Result cfg.n) QueueCheck.rate :=
  caller implementation

theorem verified :
    Verified program (FIFO.source cfg ops) (FIFO.model cfg.n)
      (FIFO.resources cfg Queue.concrete) (FIFO.Result cfg.n) := plan.verified

theorem safe {b} (path : Path program (FIFO.source cfg ops) (.boot (initial program)) b) :
    Safe program (FIFO.source cfg ops) (FIFO.model cfg.n) (FIFO.Result cfg.n) b ∧
      ¬Race.DataRace b.events ∧ Protocol.IndexedHistory (FIFO.source cfg ops) (FIFO.model cfg.n) b :=
  plan.all path

theorem total {h es o} (path : Path program (FIFO.source cfg ops) (.boot (initial program))
    (.finish h es (.final o))) :
    Protocol.bill (FIFO.source cfg ops) (FIFO.model cfg.n) QueueCheck.rate h =
      ((ops false).map QueueCheck.rate).sum + ((ops true).map QueueCheck.rate).sum ∧
    h.countP Protocol.Counters.isCommit = (ops false).length + (ops true).length ∧
    h.countP Protocol.Counters.isCall = h.countP Protocol.Counters.isCommit ∧
    h.countP Protocol.Counters.isRet = h.countP Protocol.Counters.isCommit := by
  obtain ⟨ws,x,ledger,done⟩ := (safe path).2.2
  exact Protocol.total QueueCheck.rate ledger.trace done

"""+proof+reports(REPORTS["Link"][1])+"end Campaign\n"


def intent(fifo):
    samples=fifo.spec()["schedules"]
    goal=" ∧\n    ".join(f"Actual {fifo.log(x)} {x['size']}" for x in samples)
    args=[]
    declarations=[]
    for i,sample in enumerate(samples):
        picks="["+",".join(str(bool(t)).lower() for t in sample["picks"])+"]"
        name=f"result{i}"
        declarations.append(f"private theorem {name} : Actual {fifo.log(sample)} {sample['size']} :=\n"+
                            "  reaches (picks := "+picks+") (by decide +kernel)\n\n")
        args.append(name)
    return "".join(declarations),goal,("⟨"+",".join(args)+"⟩" if len(args)>1 else args[0])


def witness(fifo,template):
    core=cut(template,"def checked :", "theorem witness :")
    declarations,goal,proof=intent(fifo)
    return uses(["FifoOpen",SDK[9]])+"""namespace Campaign
open Theseus Theseus.Library Theseus.Library.Concurrent

"""+core+declarations+f"""theorem witness :
    {goal} :=
  {proof}

#print axioms witness
end Campaign
"""


def preview_cut(fifo,model):
    samples=fifo.spec()["schedules"]
    example=samples[0]
    def lines(lo,hi=None):
        return fifo.log({"events":example["events"][lo:hi]})
    _,tid,seq,op,out,ok=example["events"][2]
    need(seq==0 and out==123 and bool(ok)==bool(op),"first commitment")
    answer=".pushed true" if op else ".popped false 123"
    arg=f".push {op}" if op else ".pop"
    chosen="witness" if len(samples)==1 else "witness.1"
    return f"""
def waiting : Log FIFO.Op FIFO.Answer := {lines(0,2)}
def chosenEvent : Event FIFO.Op FIFO.Answer := {lines(2,3)[1:-1]}
def tailLog : Log FIFO.Op FIFO.Answer := {lines(3)}
def settled := waiting ++ [chosenEvent]
theorem firstPath : Actual (settled ++ tailLog) {example['size']} := {chosen}
abbrev cutAt := Protocol.replay (FIFO.source cfg ops) (FIFO.model cfg.n)
abbrev paid := Protocol.bill (FIFO.source cfg ops) (FIFO.model cfg.n) QueueCheck.rate

theorem cut :
    Protocol.Transition (FIFO.model cfg.n) (cutAt waiting) (cutAt settled) chosenEvent ∧
    Protocol.Extension (FIFO.model cfg.n) (cutAt settled) tailLog (cutAt (settled ++ tailLog)) := by
  obtain ⟨es,path⟩ := firstPath
  obtain ⟨ws,x,ledger,_⟩ := (safe path).2.2
  exact ⟨Protocol.eventAt (h := waiting) (e := chosenEvent) (tail := tailLog) ledger.trace,
    (Protocol.prefixLaw (h := settled) (suffix := tailLog) ledger.trace).2.1⟩

theorem charged : paid waiting = 0 ∧ paid settled = {2 if op else 1} ∧
    (cutAt settled).index {str(bool(tid)).lower()} 0 =
      some (.saved ({arg}) 123 ({answer}) 123 false) := by
  exact ⟨rfl,rfl,rfl⟩

theorem actualCost :
    Actual (settled ++ tailLog) {example['size']} ∧
    paid (settled ++ tailLog) = {model['slots']} ∧
    (settled ++ tailLog).countP Protocol.Counters.isCommit = {model['calls']} := by
  obtain ⟨es,path⟩ := firstPath
  obtain ⟨bill,commits,_⟩ := total path
  exact ⟨firstPath,bill,commits⟩

theorem noSplice :
    ¬Protocol.Extension (FIFO.model cfg.n) (cutAt waiting.reverse) [chosenEvent]
      (cutAt settled) := by
  intro spliced
  have wrong := congrArg List.head? spliced.exact.2
  cases wrong

theorem noLostCharge : paid settled ≠ 0 := by
  rw [charged.2.1]
  decide

theorem noReturnCharge : paid (settled ++ {lines(3,4)}) ≠ paid settled + 1 := by
  decide +kernel

theorem wrong_size :
    ¬ (∀ h es z, Path program (FIFO.source cfg ops) (.boot (initial program))
      (.finish h es (.final (.normal z))) → z ≠ {example['size']}) := by
  intro wrong
  obtain ⟨es,path⟩ := firstPath
  exact wrong _ _ _ path rfl
"""


def audit(fifo,model):
    alias=fifo.controls()["aliased_output"].split("#print axioms")[0]
    alias=alias.replace('other := "d19"', "other := cfg.d.out").replace(
        "cfg,FIFO.config] at bound", "cfg,QueueWorkers.Input.cfg,FIFO.config] at bound")
    controls=source(CONTROL)
    duplicate=cut(controls,"theorem noDuplicate ","theorem wrongOutput ")
    lock=cut(controls,"theorem otherLocked ","def swapped ")
    frame=cut(controls,"open Logic Logic.Indexed Iris Iris.BI","end ProtocolCheck.Controls")
    return uses(["Link","Witness","Lean"])+"""namespace Campaign
open Lean Theseus Theseus.Framework Theseus.Library Theseus.Library.Concurrent
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
"""+preview_cut(fifo,model)+alias+duplicate+lock+frame+checks()+"""
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.Queue.Implementation,`Theseus.Library.Queue.Methods,
    `Theseus.Library.Concurrent.Program,`Theseus.Library.Concurrent.FifoLink,
    `Theseus.Library.Concurrent.FifoVerified,`Theseus.Library.Concurrent.FifoResults]
  importBarrier [`FifoOpen,`FifoUse,`FifoContract] (old ++ [`Witness,`Link,
    `Theseus.Library.Queue.Library,`Theseus.Library.Queue.Representation,
    `Theseus.Library.Concurrent.Scheduler,`Theseus.Applications.QueueAPI])
  importBarrier [`Link] (old ++ [`Witness,`Theseus.Library.Concurrent.Scheduler])
  importBarrier [`Witness] (old ++ [`Link,`FifoUse,`Theseus.Applications.QueueAPI])
  let some (.thmInfo proof) := (← getEnv).checked.get.find? ``plan | throwError "missing plan"
  let term := proof.value.consumeMData
  unless term.getAppFn.equal (mkConst ``caller) && term.getAppNumArgs == 2 &&
      term.appArg!.consumeMData.eta.equal (mkConst ``implementation) do
    throwError "unexpected plan supplier"
  let blocked := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Library.Queue.certified,`Theseus.Library.Queue.implementation,
    `Theseus.Library.Concurrent.Scheduler,`Campaign.witness,`Campaign.firstPath]
  audit "workers" [``caller] (blocked ++ [``implementation,``Applications.Bounded.certified])
    [``program,``job,``QueueWorkers.parse,``FIFO.extract,``QueueWorkers.Checked.prove,
     ``FIFO.verify,``QueueCheck.method,``Queue.CertifiedSpec]
  audit "provider" [``implementation] (blocked ++ [``caller])
    [``program,``header,``Applications.Bounded.certified,``Applications.Bounded.push,
     ``Applications.Bounded.pop,``Applications.Bounded.construct,``Applications.Bounded.destroy]
  audit "all paths" [``safe] blocked
    [``plan,``caller,``implementation,``Framework.Protocol.Plan.all,
     ``Framework.Protocol.Plan.step,``Framework.Protocol.lock,``Framework.Protocol.unlock,
     ``Framework.Protocol.track,``Framework.Protocol.Counters.infer,``Race.Trace.raceFree]
  audit "commit charges" [``total] blocked [``safe,``Framework.Protocol.total,``Framework.Protocol.balance]
  audit "refinement" [``linearized] blocked [``verified,``FIFO.refinement]
  audit "teardown" [``cleaned] blocked [``verified,``FIFO.teardown,``Verified.recover]
  audit "observations" [``observed] blocked [``verified,``Verified.outcome,``History.Schedule.conservation]
  audit "actual schedules" [``witness] [``verified,``caller,``implementation,``Verified,``plan]
    [``Scheduler.run,``entry,``program,``Path]
  audit "actual prefix" [``cut] [] [``safe,``witness,``Framework.Protocol.eventAt,``Framework.Protocol.prefixLaw]
  audit "actual cost" [``actualCost] [] [``witness,``total]
"""+reports(REPORTS["Audit"][1])+"end Campaign\n"


def generate(value):
    lib=library()
    c=lib.campaign.Case(FAMILY,*domain(value))
    fifo=c.library()
    pred=oracle(value)
    observed=fifo.spec()
    need(all(pred[k]==observed[k] for k in ("inputs","capacity","allowed")),"FIFO oracle disagreement")
    need(FLAGS[2:]==lib.campaign.proof_fifo.EXTERNAL and
         tuple(NATIVE[1].split("--external ")[i].strip() for i in range(1,7))==SYMBOLS,"wrapper symbols")
    src=fifo.source()
    template=fifo.proof()
    roles=dict(FifoContract=source("fuzz/FifoContract.lean"),FifoOpen=source("fuzz/FifoOpen.lean"),
               FifoUse=use(),Link=link(template),Witness=witness(fifo,template),Audit=audit(fifo,pred))
    need(list(roles)==list(ORDER)[1:],"FIFO role order")
    for name,text in roles.items():
        if name!="Audit":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS.get(name,("",[]))[1],
             "FIFO proof coverage "+name)
    return lib.asdict(c),src,roles


def runner():
    """External observation over the selected Program, loaded after all proof roles."""
    render=cut(source(RUN),"def tokens :", "end Theseus.Library.Concurrent.FIFO")
    return """import Witness

namespace Campaign
open Theseus Theseus.Library.Concurrent Theseus.Library.Concurrent.FIFO

"""+render+"""
def schedules (arg : String) : Option (List String) := do
  let c := FIFO.source cfg ops
  let n := (ops false).length + (ops true).length
  if arg = "all" then
    guard (n = 2)
    let paths ← Scheduler.run program c .all checked 1024 (List.replicate (4*n) none)
    let traces ← paths.mapM render
    guard (!traces.isEmpty)
    return "complete" :: traces.eraseDups
  else
    guard (arg.length = 4*n)
    let choices ← arg.toList.mapM fun ch => match ch with
      | '0' => some false
      | '1' => some true
      | _ => none
    let result ← fixed choices
    return [← render result]
end Campaign

def main (args : List String) : IO UInt32 := do
  let [arg] := args | return 1
  let some lines := Campaign.schedules arg | return 1
  lines.forM IO.println
  return 0
"""


def monitor(value):
    lib=library()
    fifo=lib.campaign.Case(FAMILY,*domain(value)).library()
    samples=fifo.spec()["schedules"]
    expected=oracle(value)
    need([s["size"] for s in samples]==expected["allowed"],"missing representative")
    rows=[("".join(map(str,s["picks"])),s["visible"]) for s in samples]
    if expected["calls"]==2:
        tiny=sorted(set(lib.campaign.proof_fifo.tiny(fifo.scripts,fifo.capacity)))
    else:
        tiny=None
    return rows,tiny


def read_native(data,allowed):
    lines=data.splitlines()
    need(len(lines)==4 and data=="".join(s+"\n" for s in lines) and
         all(s in {str(n) for n in allowed} for s in lines),"unexpected native FIFO observations")
    return list(map(int,lines))


def observe(t,base,tag,where,lean,gen,search):
    """Post-proof comparisons. The runner has no provider, client or oracle import."""
    value=domain((where["shape"],where["n"],where["k"]))
    need(where["family"]==FAMILY,"wrong FIFO family")
    fixed,tiny=monitor(value)
    tmp=base/"Schedules.lean"
    t.material(tmp,runner())
    runtime=base/RUNTIME
    data=(common.ROOT/RUNTIME).read_bytes()
    t.material(runtime,data)
    env=dict(t.job["env"],LEAN_PATH=":".join([*(str(base/d) for d in [*ORDER["Witness"],"Witness"]),search]))
    argv=[lean,"-j1","--run",tmp]
    for i,(picks,wanted) in enumerate(fixed):
        got=t.run(tag+"schedule-"+str(i),[*argv,picks],cwd=base,env=env)
        need(got==wanted+"\n","schedule mismatch")
    if tiny is not None:
        got=t.run(tag+"all",[*argv,"all"],cwd=base,env=env)
        lines=got.splitlines()
        need(lines[:1]==["complete"] and sorted(lines[1:])==tiny and
             got=="".join(s+"\n" for s in lines),"wrong small scheduler exploration")
    out=t.run(tag+"native",[gen,"native","case.cpp","-pthread",RUNTIME],cwd=base)
    need(runtime.read_bytes()==data and tmp.read_bytes()==runner().encode(),"changed comparison files")
    return dict(fixed=[dict(picks=k,visible=v) for k,v in fixed],complete=tiny,
                native=read_native(out,oracle(value)["allowed"]))
