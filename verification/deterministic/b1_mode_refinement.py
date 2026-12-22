"""Generated move-only clients with a checked observation and two assignment laws."""
import re
import b1_mode_pure as common
from b1_mode_search import checks, reports, source, uses

need, library = common.need, common.library
SELF = common.BASE+"b1_mode_refinement.py"
MODE, FAMILY = "refinement","unique"
SEED = 122102
HEADER = "examples/library/unique_int.hpp"
LIBRARY = "Theseus/Library/Unique/Library.lean"
MODEL = "tests/framework/views/RefineUnique.lean"
LOCAL = (HEADER,)
FLAGS = ("--link",HEADER)
NATIVE = source(LIBRARY).splitlines()[3:6]
SHAPES = list(range(6))
SHRINK = (5,240,7)
EDGES = [(0,0,0),(3,240,7),(4,30,0),(5,240,7),(1,17,0),(2,1,7),(4,0,7)]
SAMPLE_COUNT = 128
NODES = 10_000_000
ORDER = dict(Program=[],Open=["Program"],Link=["Program","Open"],Witness=["Program"],
             Checks=["Program","Open","Link","Witness"])
SDK = ["Theseus.Syntax","Theseus.Applications.OwnerRegistration","Theseus.Applications.Owner",
       "Theseus.Framework.Refinement","Theseus.Library.Unique.EventWitness",
       "Theseus.Library.Execution","Theseus.Logic.Normal"]
FILES = [SELF,MODEL,HEADER,LIBRARY,"Theseus/Framework/Refinement.lean",
         "Theseus/Library/Unique/Contract.lean","Theseus/Library/Unique/Spec.lean",
         "Theseus/Applications/OwnerRegistration.lean","Theseus/Applications/Owner.lean",
         "Theseus/Library/Unique/EventWitness.lean","Theseus/Frontend/Header.lean"]
CHECKS = ["stale-source","changed-declaration","stale-header","unclosed","oldHandle","noSecondOwner",
          "notFunctional","wrongResult","extraRelease"]
REPORTS = dict(Open=("Campaign",["caller"]),Link=("Campaign",[
    "checkRead","readRule","writeBack","getClosed","selfRule","transferRule","header",
    "implementation","closed","linked","verified","safe",*CHECKS[3:6]]),
    Witness=("Campaign",["witness","disposal"]),
    Checks=("Campaign",["exactResult",*CHECKS[6:]]))
CONFIG = dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,
              shapes=SHAPES,shrink=SHRINK,checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),
              reports=REPORTS,bodyClass="assisted",rows=["refine"],sampleCount=SAMPLE_COUNT,nodes=NODES,
              flags=list(FLAGS),layout="shift main by shape+1 lines",caller="Campaign.caller",
              mechanism="Theseus.Framework.Refinement.Operation.Checked.synthesize",rule="Campaign.readRule",
              link="Campaign.linked",safety="Campaign.safe",witness="Campaign.disposal",
              observation="Campaign.exactResult")


def domain(value):
    need(len(value)==3 and all(type(x) is int and 0<=x<=upper
         for x,upper in zip(value,(5,240,7))),"invalid Unique triple")
    return tuple(value)


def oracle(value):
    s,n,k=domain(value)
    # Track allocation identities independently of payload equality.
    inventory=[["acquire",0]]
    values=[n+k]
    if s<4:
        inventory.append(["release",0])
    else:
        values=[n,n+k,n+2*k]
        if s==5:
            values.reverse()
        inventory.extend([["acquire",1],["release",0],["acquire",2],["release",2],["release",1]])
    return dict(domain="distinct owners, live transfer, successful int allocations",inputs=values,
                caught=s>=4,inventory=inventory,allowed=[n+k])


def caller(z):
    return uses(["Program",SDK[1]])+f"""namespace Campaign
open Theseus Theseus.Library.Unique Theseus.Framework Theseus.Framework.Automatic

theorem caller {{V : View}} (owners : Spec program V) :
    Complete program {z} := by cpp_client

#print axioms caller
end Campaign
"""


GET = """
def pointerModel (V : Unique.View) (s : Site) : Model Point :=
  ⟨fun m q => V.live m s ∧ Target m q, fun γ q => V.hold γ s q⟩

def reading (V : Unique.View) (s : Site) : Operation Point Point where
  input := pointerModel V s
  output := pointerModel V s
  relates q r := r = q
  reply _ r := .value (ptr r)
  word _ _ := []
  charge _ := 1
  phases _ _ := [⟨s.root,some .live,some .live⟩]
  effect _ _ m out := Unique.Post m out 1 (fun _ => False) none

def readPlan : Operation.Synthesis (fun x y : Point => y = x) where
  choose := id
  sound _ := rfl
  unique := by
    intro q a b first second
    exact first.trans second.symm

theorem checkRead {q : Point} (get : Get p V) (ordinary : Object.Ordinary k)
    (live : V.live m s) (target : Target m q) (room : m.blocks.size + 1 ≤ 2^31)
    (hd : gather order stack = ([.ptr s.loc],vs)) :
    (reading V s).Checked γ p (.live (.invoke i getName order :: k) stack m) m q k vs := by
  refine Operation.check (op := reading V s) (x := q) (y := q) ⟨live,target⟩
    (get γ m s q k vs ordinary live target room i order stack hd) ?_
  rintro e out w ⟨ret,word,after,still,change⟩
  refine ⟨rfl,ret,word,change.size,⟨after,still⟩,?_,change⟩
  intro t mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨V.active live,V.active after⟩

theorem readRule (get : Get p V) : Get p V := by
  intro γ m s q k vs ordinary live target room i order stack hd
  have checked := checkRead (γ := γ) (i := i) get ordinary live target room hd
  refine (checked.synthesize readPlan).consequence .rfl ?_
  intro e out w
  dsimp only [Operation.result,reading,pointerModel,readPlan,id,Unique.observed]
  iintro ⟨%f,H⟩
  isplitr [H]
  · ipureintro
    exact ⟨f.result,f.events,f.valid.1,f.valid.2,f.physical⟩
  · iexact H
"""


def link(z):
    text=source(MODEL)
    need(text.count("variable {γ")==1 and text.count("theorem linked (")==1,"loan and assignment inputs")
    laws=text[text.index("variable {γ"):text.index("theorem linked (")]
    # No pre-linked programs and no old concrete provider. Install both
    # assignment branches and the synthesized pointer observation.
    return uses(["Open",SDK[2],SDK[3],SDK[-1]])+"""noncomputable section
namespace Campaign
open Theseus Theseus.Framework.Refinement Theseus.Library Theseus.Library.Unique
open Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
"""+laws+GET+f"""
theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program Applications.Owner.representation := by
  have raw := Applications.Owner.implementation header
  exact ⟨raw.empty,raw.adopt,raw.move,readRule raw.get,raw.release,raw.reset,
    transferRule raw.assign,selfRule raw.self,raw.destroy⟩

theorem closed : GetClosed program Applications.Owner.representation :=
  getClosed implementation.get

theorem linked : Framework.Automatic.Complete program {z} := caller implementation

theorem verified : VerifiedMain program (· = {z}) (fun _ => False) := linked.verified

theorem safe : NormalResult program {z} := verified.normal
"""+reports(REPORTS["Link"][1])+"end Campaign\n"


def witness(owner,z):
    theorem="order_witness" if owner.caught else "moved_witness"
    return uses(["Program",SDK[4],SDK[5]])+f"""namespace Campaign
open Theseus Theseus.Library Theseus.Library.Unique
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
private theorem done : run program 1200 (initial program) = some (.normal {z}) :=
  Execution.completed 1200 (by decide +kernel)
theorem witness : OutcomeOf program (.normal {z}) := initial_sound done
theorem disposal : {owner.projection()} :=
  Events.{theorem} done (by decide +kernel)
"""+reports(REPORTS["Witness"][1])+"end Campaign\n"


def audit(owner,z):
    release=len(owner.spec()["inventory"])+2
    affected=(",``Applications.Owning.assign,``Applications.Owning.self" if owner.caught else "")
    return uses(["Link","Witness","Lean"])+f"""namespace Campaign
open Lean Theseus Theseus.Logic Theseus.Library.Unique

example : {owner.projection()} := disposal

theorem notFunctional :
    ¬ Framework.Refinement.Operation.Functional (fun q h => targetOf h = q) := by
  intro f
  have same : (some (1,2) : Holding) = some (1,3) :=
    f (x := some 1) rfl rfl
  cases same

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {z} :=
  ⟨VerifiedMain.only verified, fun h => h.symm ▸ witness⟩

theorem wrongResult : ¬ VerifiedMain program (· = {z+1}) (fun _ => False) := by
  intro wrong
  have bad : Outcome.normal {z} = .normal {z+1} := VerifiedMain.only wrong witness
  cases bad

set_option maxHeartbeats 5000000 in
theorem extraRelease : (AllocationTrace.record program 1200 (initial program)).length ≠ {release} := by
  decide +kernel
"""+checks()+"""
set_option maxHeartbeats 27000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.Unique.Link,`Theseus.Library.Unique.Client,
    `Theseus.Library.Unique.Implementation,`Theseus.Library.Unique.Results]
  importBarrier [`Open] (old ++ [`Link,`Witness,`Theseus.Applications.Owner,
    `Theseus.Library.Unique.Library,`Theseus.Library.Unique.Layout,`Theseus.Framework.Refinement])
  importBarrier [`Link] (old ++ [`Witness])
  importBarrier [`Witness] [`Open,`Link,`Theseus.Applications.Owner,`Theseus.Applications.OwnerRegistration]
  let some (.thmInfo proof) := (← getEnv).checked.get.find? ``linked
    | throwError "missing concrete link"
  let term := proof.value.consumeMData
  unless term.getAppFn.equal (mkConst ``caller) && term.getAppNumArgs == 2 &&
      term.appArg!.consumeMData.eta.equal (mkConst ``implementation) do
    throwError "unexpected refinement supplier"
  let oldProof := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Library.Unique.implementation,`Theseus.Library.Unique.Client,`Theseus.Library.Unique.Caller,
    `Theseus.Logic.adequacy,`Theseus.AllocationTrace.record,`Campaign.witness]
  audit "caller" [``caller] (oldProof ++ [``implementation,`Theseus.Applications.Owner])
    [``program,``Library.Unique.Spec,``Applications.Owning.read,``Applications.Owning.cleanup"""+affected+"""]
  audit "installed body" [``implementation] (oldProof ++ [``caller,``verified])
    [``program,``header,``Applications.Owner.implementation,``Applications.Owner.observe,
     ``readRule,``checkRead,``readPlan,``selfRule,``transferRule,``separation,``movePlan,
     ``Framework.Refinement.Operation.check,``Framework.Refinement.Operation.Checked.escape,
     ``Framework.Refinement.Operation.Checked.synthesize]
  audit "loan" [``closed] oldProof
    [``implementation,``getClosed,``Framework.Refinement.Loan.use,``Library.Unique.View.borrow]
  audit "linked" [``verified] oldProof
    [``linked,``caller,``implementation,``Framework.Automatic.Complete.verified]
  audit "independent" [``witness,``disposal] [``caller,``implementation,``VerifiedMain,``wp]
    [``program,``Library.Execution.completed,``AllocationTrace.Projection]
  audit "result" [``exactResult] [] [``witness,``verified]
"""+reports(REPORTS["Checks"][1])+"end Campaign\n"


def generate(value):
    lib=library()
    s,n,k=domain(value)
    c=lib.campaign.Case(FAMILY,s,n,k)
    owner=c.library()
    need(owner.spec()==oracle(value),"Unique oracle disagreement")
    src=owner.source()
    need(src.count("int main()")==1 and src.startswith('#include "'+HEADER+'"\n'),"Unique source identity")
    src=src.replace("int main()","\n"*(s+1)+"int main()")
    z,=oracle(value)["allowed"]
    roles=dict(Open=caller(z),Link=link(z),Witness=witness(owner,z),Checks=audit(owner,z))
    need(list(roles)==list(ORDER)[1:],"Unique role order")
    for name,text in roles.items():
        if name!="Checks":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"Unique proof coverage "+name)
    return lib.asdict(c),src,roles
