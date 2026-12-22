"""Generate checked reconstruction recipes at all reached guards and a final owner read."""
import json
import re
import b1_mode_pure as common
import b1_mode_refinement as owner
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_reconstruction.py"
MODE,FAMILY="reconstruction","unique"
SEED=122106
HEADER,LIBRARY=owner.HEADER,owner.LIBRARY
LOCAL,FLAGS,NATIVE=owner.LOCAL,owner.FLAGS,owner.NATIVE
BASE="tests/framework/plan/"
GATE,METHOD,CERT,CONTROL,RECIPE,AUDIT=[BASE+name+".lean" for name in
    ("JoinGate","MixOwnerMethod","MixOwnerCertificate","MixOwnerControls","RecipeControls","MixOwnerAudit")]
SDK=["Theseus.Syntax","Theseus.Applications.OwnerRegistration","Theseus.Framework.Spatial",
     "Theseus.Framework.Join","Theseus.Framework.Automatic.Gate","Theseus.Framework.SeparationPlan",
     "Theseus.Framework.Reconstruction","Theseus.Applications.Owner","Theseus.Logic.Normal",
     "Theseus.Library.Unique.EventWitness","Theseus.Library.Execution"]
FILES=[SELF,owner.SELF,HEADER,LIBRARY,GATE,METHOD,CERT,CONTROL,RECIPE,AUDIT,
       *(x.replace(".","/")+".lean" for x in SDK),"Theseus/Framework/Separation.lean",
       "Theseus/Framework/Automatic/Mode.lean","Theseus/Applications/OwnerObserve.lean"]
ORDER=dict(Program=[],Open=["Program"],Link=["Program","Open"],Witness=["Program"],
           Checks=["Program","Open","Link","Witness"])
EDGES=[(0,4,3),(1,0,0),(2,240,7),(3,94,1),(4,1,2),(5,238,7)]
SAMPLE_COUNT=192
SHAPES=list(range(6))
SHRINK=(5,240,7)
NODES=20_000_000
CHECKS=["stale-source","changed-declaration","stale-header","rejectLostOrder","rejectPointee",
        "recover","rejectDuplicate","rejectDropped","wrongResult"]
REPORTS=dict(Open=("Campaign",["caller"]),Link=("Campaign",["header","implementation","linked","verified","safe"]),
             Witness=("Campaign",["witness","disposal"]),
             Checks=("Campaign",["exactResult",*CHECKS[3:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,shrink=SHRINK,
            checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
            rows=["join"],sampleCount=SAMPLE_COUNT,nodes=NODES,flags=list(FLAGS),
            mechanism="cpp_reconstruct + Join.fork + cpp_take_checked",layout="guard orders and reachability",
            rule="MixOwner.call",caller="Campaign.caller",link="Campaign.linked",
            safety="Campaign.safe",witness="Campaign.disposal",observation="Campaign.exactResult")
domain=owner.domain


def oracle(value):
    s,n,k=domain(value)
    tests=[("ab","&&"),("ba","&&")]
    if s<2:
        tests=[tests[s]]
    elif s&1:
        tests.reverse()
    tests.append(("ab" if s in (0,3,4) else "ba","||"))
    examined=[]
    for ids,op in tests:
        both=(op=="&&" and ids[0]=="b") or (op=="||" and ids[0]=="a")
        examined.append(ids if both else ids[0])
    need({len(e) for e in examined}=={1,2},"short and long predecessor coverage")
    return dict(inputs=[n+k],domain="one successful allocation, distinct move destination and source",
                allowed=[n+k],inventory=[["acquire",0],["release",0]],guards=tests,reads=examined,
                demands=sum(map(len,examined))+1)


def diversity(sample):
    models=[oracle(v) for v in sample]
    need({v[0] for v in sample}==set(SHAPES) and {m["demands"] for m in models}=={4,5,6} and
         {v[2] for v in sample}==set(range(8)),"insufficient recipe shapes")


def cpp(m):
    x,=m["inputs"]
    lines=[f'#include "{HEADER}"',"","int main() {",f"  UniqueInt a(new int({x}));",
           "  UniqueInt b(static_cast<UniqueInt&&>(a));"]
    for j,((first,second),op) in enumerate(m["guards"]):
        test=f"{first}.get() != nullptr {op} {second}.get() != nullptr"
        if op=="||":
            test="!("+test+")"
        reply=str(251+j)
        lines.append(f"  if ({test}) return {reply};")
    return "\n".join(lines+["  return *b.get();","}",""])


def cut(path,start,stop):
    text=source(path)
    need(text.count(start)==text.count(stop)==1 and text.index(start)<text.index(stop),path)
    return text[text.index(start):text.index(stop)]


def support():
    method=cut(METHOD,"noncomputable section\n","theorem direct :")
    method+=cut(METHOD,"theorem call (method :","open Lean Elab Tactic in")
    method+="""
theorem payload {j : Nat} {x : Int} {i' l' : Info} (method : Get p V)
    (cut : Focus id ⟨s,some (j,x)⟩ ⟨s,some (j,x)⟩ xs zs zs xs)
    (found : selected id s xs) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n + 1 ≤ 2^31) (route : Demand V s (some (j,x)) zs) :
    Automatic.Expression (interface V) p xs n
      (.cast i' "LValueToRValue" (.unary l' "*" false
        (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))])))
      (.num x) xs 1 :=
  Automatic.Expression.deref (MixOwner.call method cut found ty cast space rfl route)
    (Applications.Owning.borrow cut)

end MixOwner
end

"""
    gate=cut(GATE,"noncomputable section\n","end GateJoin") + "end GateJoin\nend\n\n"
    cert=cut(CERT,"noncomputable section\n","#print axioms links")+"end MixOwner\nend\n\n"
    return method+gate+cert


def render(count):
    return ("  | [] 1 => cpp_automatic_start\n"
            f"  | [0] {count} => repeat' first | apply GateJoin.gate false | apply GateJoin.gate true | cpp_automatic_step\n"
            +"".join(f"  | [0,{j}] 0 => exact MixOwner.checked\n" for j in range(count-1))
            +f"  | [0,{count-1}] by_hand\n")


def prefix(role,text):
    if role!="Open":
        return ""
    counts=re.findall(r"^  \| \[0\] (\d+) => repeat'",text,re.M)
    need(len(counts)==2 and counts[0]==counts[1] and counts[0] in ("4","5","6"),"recipe multiplicity")
    n=int(counts[0])
    need(text.count(render(n))==2,"unmatched recipe or application")
    paths=[([],1),([0],n),*(( [0,i],0) for i in range(n))]
    return json.dumps([dict(path=p,children=c,route=None,manual=(p==[0,n-1])) for p,c in paths],
                      sort_keys=True,separators=(",",":"))+"\n"


def caller(m):
    y,=m["allowed"]
    recipe=render(m["demands"])
    return uses(["Program",*SDK[1:7]])+support()+f"""namespace Campaign
open Theseus Library.Unique Framework.Automatic
attribute [-cpp_operation] Theseus.Applications.Owning.get Theseus.Applications.Owning.read
attribute [local cpp_operation] MixOwner.call MixOwner.payload

set_option maxHeartbeats 18000000
theorem caller {{V : View}} (owners : Spec program V) : Complete program {y} := by
  cpp_recipe?
{recipe}  cpp_reconstruct against (Complete program {y})
{recipe}  exact MixOwner.checked
"""+reports(REPORTS["Open"][1])+"end Campaign\n"


def link(y):
    return uses(["Open",*SDK[7:9]])+f"""namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Unique Theseus.Framework.Automatic

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program Applications.Owner.representation :=
  Applications.Owner.implementation header

theorem linked : Complete program {y} := caller implementation

theorem verified : VerifiedMain program (· = {y}) (fun _ => False) := linked.verified

theorem safe : NormalResult program {y} := verified.normal
"""+reports(REPORTS["Link"][1])+"end Campaign\n"


def audit(m):
    n=len(m["guards"])
    d=m["demands"]
    shorts=sum(len(x)==1 for x in m["reads"])
    y,=m["allowed"]
    raw=cut(CONTROL,"def bothOrders ","#print axioms rejectLostOrder")
    plain='  | some (.branch (.binary _ _ (.binary i "!=" e r) _) _ _) =>'
    negated='  | some (.branch (.unary _ "!" false (.binary _ _ (.binary i "!=" e r) _)) _ _) =>'
    need(raw.count(plain)==1,"comparison projection")
    raw=raw.replace(plain,plain[:-3]+"\n"+negated)
    left="bothOrders 2 m k vs one ∧ bothOrders 3 m k vs one := by\n  constructor"
    need(raw.count(left)==1,"lost-order check")
    raw=raw.replace(left," ∧ ".join(f"bothOrders {i+2} m k vs one" for i in range(n))+
                    " := by\n  refine ⟨"+",".join(["?_"]*n)+"⟩")
    raw=raw.replace("  fail_if_success\n    cpp_reconstruct","  check_recipe_rollback\n    cpp_reconstruct")
    rollback=cut(RECIPE,"open Lean Meta Elab Tactic\n","/-- All unsuccessful attempts")
    count=cut(AUDIT,"private def uses (key : Name)","private def importsFor")
    rollback=rollback.replace("open Lean Meta Elab Tactic\n","open Lean Meta Elab Tactic in\n")
    return uses(["Link","Witness","Lean"])+"""namespace Campaign
open Theseus Framework Framework.Automatic Library.Unique MixOwner

"""+rollback+"""
"""+raw+"""
theorem rejectDuplicate :
    Separation.check ⟨.pair (.leaf receiver) (.leaf receiver),[0],.leaf receiver,.leaf receiver⟩
      (.pair (.leaf receiver) (.leaf receiver)) (.leaf receiver) (.leaf receiver) = false := by decide

theorem rejectDropped :
    Separation.check ⟨splitGoal.source,[0],.leaf receiver,.leaf pointee⟩
      splitGoal.source (.leaf receiver) (.leaf pointee) = false := by decide
"""+f"""
open Theseus.Logic

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {y} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ witness⟩

theorem wrongResult : ¬ VerifiedMain program (· = {y+1}) (fun _ => False) := by
  intro wrong
  have bad : Outcome.normal {y} = .normal {y+1} := VerifiedMain.only wrong witness
  cases bad

open Lean
"""+count+checks()+f"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.Unique.Link,`Theseus.Library.Unique.Client,`Theseus.Library.Unique.Implementation]
  importBarrier [`Open] (old ++ [`Link,`Witness,`Theseus.Applications.Owner,`Theseus.Library.Unique.Library])
  importBarrier [`Link] (old ++ [`Witness])
  importBarrier [`Witness] [`Open,`Link,`Theseus.Applications.Owner,`Theseus.Applications.OwnerRegistration]
  let some (.thmInfo result) := (← getEnv).checked.get.find? ``caller | throwError "missing open recipe"
  for (key,n) in [(``MixOwner.call,{d-1}),(``MixOwner.payload,1),(``MixOwner.checked,{d}),
      (``GateJoin.gate,{n}),(``Right.short,{shorts}),(``Right.more,{n-shorts})] do
    unless uses key result.value == n do throwError "wrong usage count for {{key}}"
  let denied := [``Applications.Owning.get,``Applications.Owning.read,``Automatic.Expression.gate,
    `MixOwner.direct,`GuardMove,`GateJoin.client,``witness,``disposal,``recover,
    ``Theseus.run,``OutcomeOf,``AllocationTrace.record]
  audit "caller" [``caller] (denied ++ [``implementation,`Theseus.Applications.Owner])
    [``program,``Library.Unique.Spec,``MixOwner.call,``MixOwner.payload,``MixOwner.checked,
     ``MixOwner.links,``Separation.atTarget,``Separation.replay,``Separation.sound,``Take.rule,
     ``GateJoin.gate,``GateJoin.tail,``GateJoin.observe,``Join.Edge.inject,``Join.fork,``Join.bind,
     ``Applications.Owning.move,``Applications.Owning.cleanup,``Applications.Owning.borrow,
     ``Right.short,``Right.more,``Run.ret,``Run.branch]
  audit "linked" [``verified] denied [``linked,``caller,``implementation,``header,``Applications.Owner.implementation]
  audit "witness" [``witness,``disposal] [``caller,``implementation,``VerifiedMain]
    [``program,``Library.Execution.completed,``AllocationTrace.record_sound]
  audit "answer" [``exactResult] [] [``verified,``witness]
"""+reports(REPORTS["Checks"][1])+"end Campaign\n"


def generate(value):
    lib=library()
    s,n,k=domain(value)
    c=lib.campaign.Case(FAMILY,s,n,k)
    model=oracle(value)
    donor=lib.campaign.Case(FAMILY,0,n,k).library()
    need(donor.spec()["allowed"]==model["allowed"] and donor.spec()["inventory"]==model["inventory"],
         "guarded move projection")
    y,=model["allowed"]
    roles=dict(Open=caller(model),Link=link(y),Witness=owner.witness(donor,y),Checks=audit(model))
    need(list(roles)==list(ORDER)[1:],"owner gate roles")
    for name,text in roles.items():
        if name!="Checks":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"gate reports")
    return lib.asdict(c),cpp(model),roles
