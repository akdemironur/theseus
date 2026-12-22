"""Generate move, readoption and unwind clients over a public nonthrowing destructor."""
import re
import b1_mode_pure as common
import b1_mode_refinement as owner
import b1_mode_reconstruction as recipes
from b1_mode_search import checks, reports, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_lifetime.py"
MODE,FAMILY="lifetime","unique"
SEED=122105
HEADER,LIBRARY=owner.HEADER,owner.LIBRARY
LOCAL,FLAGS,NATIVE=owner.LOCAL,owner.FLAGS,owner.NATIVE
SDK=["Theseus.Syntax","Theseus.Framework.Automatic.Mode","Theseus.Applications.OwnerTransfer",
     "Theseus.Applications.Owner","Theseus.Logic.Normal","Theseus.RunTrace",
     "Theseus.Library.Dynamic.EventWitness","Theseus.Library.Execution"]
FILES=[SELF,owner.SELF,recipes.SELF,HEADER,LIBRARY,*(x.replace(".","/")+".lean" for x in SDK),
       "Theseus/Framework/Automatic/Finish.lean","Theseus/Applications/OwnerLedger.lean",
       "Theseus/Library/Unique/Leave.lean","Theseus/Library/Unique/Cleanup.lean",
       "Theseus/Applications/OwnerRegistration.lean"]
ORDER=dict(Program=[],Open=["Program"],Link=["Program","Open"],Witness=["Program"],
           Checks=["Program","Open","Link","Witness"])
EDGES=[(0,0,0),(1,17,3),(2,240,7),(3,239,6),(4,1,2),(5,240,7)]
SAMPLE_COUNT=192
SHAPES=list(range(6))
SHRINK=(5,240,7)
NODES=20_000_000
CHECKS=["stale-source","changed-declaration","stale-header","noLostOwner","noDuplicate",
        "noSurvivor","rejectForward","wrongResult"]
REPORTS=dict(Open=("Campaign",["retire","unwindPlan","caller"]),Link=recipes.REPORTS["Link"],
             Witness=("Campaign",["witness","disposal","entered"]),
             Checks=("Campaign",["exactResult",*CHECKS[3:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,shrink=SHRINK,
            checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
            rows=["recovery"],sampleCount=SAMPLE_COUNT,nodes=NODES,flags=list(FLAGS),
            mechanism="Destroy.leave + Automatic.unwind",layout="three cleanup schedules with optional self move",
            rule="Campaign.retire",caller="Campaign.caller",link="Campaign.linked",
            safety="Campaign.safe",witness="Campaign.disposal",observation="Campaign.exactResult")
domain=owner.domain


def oracle(value):
    s,n,k=domain(value)
    schedule=("reset","retain","move")[s%3]
    # Distinct acquisition ids survive even when objects become empty.
    last=[1,2] if schedule=="retain" else [2,1]
    size=1+5+5+5+1+int(s>=3)
    # Declaration roots from the public charges, never used in the open proof.
    roots=[1,6,size]+([size+6+1+3] if schedule=="move" else [])
    inventory=[["acquire",0],["acquire",1],["release",0],["acquire",2]]
    inventory.extend(["release",i] for i in last)
    return dict(inputs=[n,n+k+1,n+k+8],domain="distinct owners, successful int allocations",
                allowed=[n+k+1],inventory=inventory,selfMove=s>=3,schedule=schedule,
                blocks=[2,7,size+6+1],entries=roots[::-1])


def diversity(sample):
    models=[oracle(v) for v in sample]
    need(len({(m["selfMove"],m["schedule"]) for m in models})==6 and
         {v[2] for v in sample}==set(range(8)),"insufficient recovery shapes")


def cpp(m):
    x,y,z=m["inputs"]
    lines=[f'#include "{HEADER}"',"","int main() {","  try {",
           f"    UniqueInt a(new int({x}));",f"    UniqueInt b(new int({y}));",
           "    a = static_cast<UniqueInt&&>(b);","    if (b.get() != nullptr) return 251;"]
    if m["selfMove"]:
        lines.append("    a = static_cast<UniqueInt&&>(a);")
    lines.extend(["    UniqueInt c(a.release());","    if (a.get() != nullptr) return 252;",
                  f"    b.reset(new int({z}));"])
    if m["schedule"]=="reset":
        lines.append("    b.reset(nullptr);")
    if m["schedule"]=="move":
        lines.append("    UniqueInt d(static_cast<UniqueInt&&>(b));")
    return "\n".join(lines+["    throw *c.get();","  } catch (int answer) {",
                            "    return answer;","  }","}",""])


def caller(y):
    return uses(["Program",*SDK[1:3]])+"""noncomputable section
namespace Campaign
open Theseus Library Library.Unique Applications.Owning Framework Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program} {V : View} {xs : List Item} {m : Memory} {rest : List Scope}
  {k : Code} {vs : Stack} {γ : GName}

structure Settled (V : View) (xs : List Item) (rest : List Scope) (m out : Memory)
    (ev : Word) : Prop where
  entered : ev = entries xs
  remaining : Remaining (interface V) xs rest m out xs.length
  disposed : ∀ j, owns xs j → out.blocks[j]? = some none
  once : ∀ j, Target m (some j) → owns xs j → (disposeList xs).count j = 1

theorem retire (d : Destroy p V) (live : V.liveItems m xs) (sc : m.scopes = lexical xs :: rest)
    (rt : (Memory.mk m.blocks rest).constantFloor = none) (room : m.blocks.size + xs.length ≤ 2^31) :
    Rule γ p (.live (.leave :: k) vs m) m (V.items γ xs) k vs
      (fun e out w => iprop(⌜e = .fall ∧ Settled V xs rest m out w⌝)) := by
  refine Rule.consequence (d.leave live sc rt room) ?_ ?_
  · exact BIBase.Entails.rfl
  intro e out w
  iintro %facts
  obtain ⟨rfl,rfl,mid,cleared,rfl⟩ := facts
  ipureintro
  exact ⟨rfl,rfl,⟨rfl,cleared.size,cleared.other,fun _ _ => cleared.survivor⟩,
    cleared.expired,fun _ target held => cleared.once target held⟩

theorem unwindPlan (d : Destroy p V) : Cleanup (interface V) p xs xs.length := by
  intro m rest γ k vs live sc rt room
  refine Rule.consequence (retire d live sc rt room) ?_ ?_
  · exact BIBase.Entails.rfl
  intro e out w
  iintro %facts
  ipureintro
  exact ⟨facts.1,facts.2.remaining⟩

section
@[local cpp_ledger] def transitions (spec : Spec p V) : Provider p Item :=
  ⟨interface V,List.length,unwindPlan spec.destroy⟩

attribute [local cpp_operation] Applications.Owning.fresh Applications.Owning.move
  Applications.Owning.take Applications.Owning.get Applications.Owning.read
  Applications.Owning.self Applications.Owning.assign Applications.Owning.resetNew
  Applications.Owning.resetNull

set_option maxHeartbeats 16000000 in
"""+f"""theorem caller (owners : Spec program V) : Complete program {y} := by cpp_client
end
"""+reports(REPORTS["Open"][1])+"end Campaign\n"


def tickets(roots):
    return "["+",".join('.entered ⟨⟨%s,0⟩,0,"_ZN9UniqueIntD1Ev"⟩'%j for j in roots)+"]"


def witness(m,y):
    events=[f".{tag} ⟨{m['blocks'][j]},false,1⟩" for tag,j in m["inventory"]]
    return uses(["Program",*SDK[5:]])+f"""namespace Campaign
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
private theorem fixed : run program 2000 (initial program) = some (.normal {y}) :=
  Library.Execution.completed 2000 (by decide +kernel)

theorem witness : OutcomeOf program (.normal {y}) := initial_sound fixed

def actions : List AllocationTrace.Event :=
  [{",".join(events)},.boundary []]

theorem disposal : AllocationTrace.Projection program .all (initial program) actions
    (.final (.normal {y})) := by
  have observed : AllocationTrace.record program 2000 (initial program) = actions :=
    by decide +kernel
  rw [← observed]
  exact AllocationTrace.record_sound fixed

def order : List RollbackTrace.Event := {tickets(m["entries"])}

private def normal : Option (List RollbackTrace.Event × Outcome) →
    Option (List RollbackTrace.Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

private theorem extract {{r : Option (List RollbackTrace.Event × Outcome)}}
    (h : normal r = some (order,{y})) : r = some (order,.normal {y}) := by
  match r with
  | some (w,.normal n) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

theorem entered : RollbackTrace.Walk program .fixed (initial program) order (.final (.normal {y})) :=
  RollbackTrace.record_sound (fuel := 2000) (extract (by decide +kernel))
"""+reports(REPORTS["Witness"][1])+"end Campaign\n"


def audit(m,y):
    required=["fresh","assign","get","take","resetNew","read"]
    if m["selfMove"]:
        required.append("self")
    if m["schedule"]!="retain":
        required.append({"reset":"resetNull","move":"move"}[m["schedule"]])
    demanded=",".join("``Applications.Owning."+f for f in required)
    excluded=",".join("``Applications.Owning."+f for f in ("self","resetNull","move") if f not in required)
    return uses(["Link","Witness","Lean"])+"""namespace Campaign
open Theseus Library Library.Unique Applications.Owning Framework Framework.Automatic Logic

variable {V : View} {xs : List Item} {m out : Memory} {rest : List Scope} {ev : Word}
    {j n : Nat}

theorem noLostOwner (before : Frame (interface V) xs rest n m)
    (active : Target m (some j)) : ∃ a ∈ xs, targetOf a.held = some j := by
  obtain ⟨b,alloc,plain⟩ := active
  obtain ⟨a,h,covered⟩ := before.cover j b alloc.present
  rcases show a.owns j from covered with hit|held
  · exact False.elim (V.outside (before.live a h).1 ⟨b,alloc,plain⟩ hit)
  · exact ⟨a,h,held⟩

theorem noDuplicate (paid : Settled V xs rest m out ev) (active : Target m (some j))
    (held : owns xs j) : ¬ 2 ≤ (disposeList xs).count j := by
  rw [paid.once j active held]
  decide

theorem noSurvivor (paid : Settled V xs rest m out ev) (held : owns xs j) :
    ¬ Target out (some j) := fun stale => stale.absent (paid.disposed j held)

"""+f"""theorem rejectForward (o : Outcome) :
    ¬ RollbackTrace.Walk program .fixed (initial program) order.reverse (.final o) := by
  intro wrong
  exact (show order.reverse ≠ order by decide) (entered.unique wrong).1

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {y} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ witness⟩

theorem wrongResult : ¬ VerifiedMain program (· = {y+1}) (fun _ => False) := by
  intro wrong
  have bad : Outcome.normal {y} = .normal {y+1} := VerifiedMain.only wrong witness
  cases bad

open Lean
"""+checks()+f"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.Unique.Link,`Theseus.Library.Unique.Client,`Theseus.Library.Unique.Implementation]
  importBarrier [`Open] (old ++ [`Link,`Witness,`Theseus.Applications.Owner,
    `Theseus.Applications.OwnerRegistration,`Theseus.Library.Unique.Library])
  importBarrier [`Link] (old ++ [`Witness])
  importBarrier [`Witness] [`Open,`Link,`Theseus.Applications.Owner,`Theseus.Applications.OwnerRegistration]
  let denied := [``Applications.Owning.cleanup,``witness,``disposal,``entered,``noLostOwner,
    ``Theseus.run,``OutcomeOf,``RollbackTrace.record,``AllocationTrace.record]
  audit "caller" [``caller] (denied ++ [``implementation,`Theseus.Applications.Owner,{excluded}])
    [``program,``Library.Unique.Spec,``retire,``unwindPlan,``Library.Unique.Destroy.leave,
     ``Library.Unique.Destroy.all,``Library.Unique.Cleared.once,``Run.raise,``Run.catching,
     ``Automatic.unwind,``Automatic.receive,``Library.Catch.return_value,{demanded}]
  audit "linked" [``verified] denied [``linked,``caller,``implementation,``header,``Applications.Owner.implementation]
  audit "witness" [``witness,``disposal,``entered] [``caller,``implementation,``VerifiedMain]
    [``program,``Library.Execution.completed,``AllocationTrace.record_sound,``RollbackTrace.record_sound]
  audit "answer" [``exactResult] [] [``verified,``witness]
"""+reports(REPORTS["Checks"][1])+"end Campaign\n"


def generate(value):
    lib=library()
    s,n,k=domain(value)
    c=lib.campaign.Case(FAMILY,s,n,k)
    model=oracle(value)
    y,=model["allowed"]
    roles=dict(Open=caller(y),Link=recipes.link(y),Witness=witness(model,y),Checks=audit(model,y))
    need(list(roles)==list(ORDER)[1:],"lifetime role inventory")
    for name,text in roles.items():
        if name!="Checks":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"unwind reports")
    return lib.asdict(c),cpp(model),roles
