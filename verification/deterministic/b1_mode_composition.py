"""Generate mixed clients over an IntList and a relocated UniqueInt layout."""
import re
import b1_mode_pure as common
import b1_mode_views as lists
import b1_mode_refinement as owner
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_composition.py"
MODE,FAMILY="composition","list"
SEED=122108
BASE="tests/framework/views/"
HEADER=BASE+"mixed_list.hpp"
LOCAL=(HEADER,lists.HEADER,owner.HEADER)
FLAGS=("--link",HEADER,"--include","examples/library")
NATIVE_FLAGS=("-Iexamples/library",)
EDGES=[(0,0,0),(1,17,5),(2,120,6),(3,230,8)]
domain=lists.domain


def oracle(value):
    s,n,k=domain(value)
    target="second" if s&1 else "first"
    data=[n+k]+([n] if s&2 else [])
    actions=[["acquire",j] for j in range(len(data))]
    actions.extend(["release",j] for j in reversed(range(len(data))))
    return dict(domain="two distinct lists, empty handle, successful allocations",inputs=data,
                allowed=[n+k+1 if s&1 else n],receiver=target,inventory=actions,answers=[n,n+k+1])


def cpp(m):
    lines=[f'#include "{HEADER}"',"","int main() {","  IntList first;","  UniqueInt token;",
           "  IntList second;"]
    lines.extend(f"  {m['receiver']}.push_front({x});" for x in m["inputs"])
    first,second=m["answers"]
    lines.extend(["  if (token.get() != nullptr) return 249;",
                  "  if (first.empty() && second.empty()) return 250;",
                  f"  if (first.empty()) return {second};",f"  return {first};","}",""])
    return "\n".join(lines)


MODEL,PROVIDER,DEPS=[BASE+"Mixed"+f+".lean" for f in ("List","Link","Audit")]
SDK=["Theseus.Syntax","Theseus.Framework.MixedTable","Theseus.Applications.Mixed.ClassModels",
     "Theseus.Applications.Mixed.ClassProviders","Theseus.Applications.ChainAPI",
     "Theseus.Applications.OwnerEnd","Theseus.Framework.Shift","Theseus.Logic.Normal",
     "Theseus.RunTrace","Theseus.Library.Dynamic.EventWitness","Theseus.Library.Execution"]
FILES=[SELF,lists.SELF,owner.SELF,*LOCAL,MODEL,PROVIDER,DEPS,
       *(x.replace(".","/")+".lean" for x in SDK),"Theseus/Framework/Automatic/PublicClass.lean"]
ORDER=dict(Program=[],Open=["Program"],Link=["Program","Open"],Witness=["Program"],
           Checks=["Program","Open","Link","Witness"])
SAMPLE_COUNT=192
SHAPES=list(range(4))
SHRINK=(3,230,8)
NODES=20_000_000
CHECKS=["stale-source","changed-declaration","stale-header","stale-list","stale-owner",
        "staleKey","rejectGrouping","wrongResult"]
REPORTS=dict(Open=("Campaign",["caller","firstStep"]),Link=("Campaign",["aggregate","chain",
    "closure","relocated","query","observe","destroy","construct","owner","linked","verified","safe"]),
    Witness=("Campaign",["witness","disposal","entered"]),
    Checks=("Campaign",["exactResult",*CHECKS[5:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,shrink=SHRINK,
            checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
            rows=["composition"],sampleCount=SAMPLE_COUNT,nodes=NODES,flags=list(FLAGS),
            nativeFlags=list(NATIVE_FLAGS),mechanism="Together + actual prefix and relocated owner",
            layout="one or two pushes to the older or newer list",rule="Campaign.owner",caller="Campaign.caller",
            link="Campaign.linked",safety="Campaign.safe",witness="Campaign.disposal",
            observation="Campaign.exactResult")


def diversity(sample):
    need({v[0] for v in sample}==set(SHAPES) and {v[2] for v in sample}==set(range(9)),
         "insufficient mixed shapes")


def part(path,start,end):
    text=source(path)
    need(text.count(start)==text.count(end)==1 and text.index(start)<text.index(end),path)
    return text[text.index(start):text.index(end)]


def caller(y):
    text=part(MODEL,"variable {V : Class.Realization","abbrev Item :=")
    need(text.count("theorem client")==1 and text.count("Complete program 42")==1,"mixed caller type")
    text=text.replace("theorem client","theorem caller").replace("Complete program 42",f"Complete program {y}")
    first=part(MODEL,"def first :=","/-- error: no matching operation rule")
    return uses(["Program",*SDK[1:3]])+"""noncomputable section
namespace Campaign
open Theseus Applications.Mixed Framework.Automatic

set_option maxHeartbeats 12000000
"""+text+first+reports(REPORTS["Open"][1])+"end Campaign\n"


def link(y):
    body=part(PROVIDER,"def key :=","theorem complete :")
    return uses(["Open",*SDK[3:8]])+"""noncomputable section
namespace Campaign
open Theseus Logic Logic.Indexed Library Library.Unique Framework Framework.Automatic
open Iris Iris.BI
local bi (IProp CppGF)

def header : Program := {program with funcs := program.funcs.take 16}

theorem aggregate : Header.Linked header program := by
  constructor <;> first | rfl | decide

theorem chain : Header.Linked IntList.library program := by
  constructor <;> first | rfl | decide

theorem closure :
    header.funcs.length = 16 ∧ (program.funcs.drop 16).map Func.name = ["main"] ∧
    (header.records.map Record.name) = ["IntListNode","IntList","UniqueInt"] := ⟨rfl,rfl,rfl⟩

"""+body+f"""theorem linked : Complete program {y} := by
  obtain ⟨storage,start,change,test⟩ := Chains.laws (Applications.Nodes.implementation chain)
  obtain ⟨drop,acquire,look⟩ := owner
  exact caller ⟨storage.destroy,drop⟩ start acquire change test look

theorem verified : VerifiedMain program (· = {y}) (fun _ => False) := linked.verified

theorem safe : NormalResult program {y} := verified.normal
"""+reports(REPORTS["Link"][1])+"end Campaign\n"


def witness(m,y):
    events=[f".{a} ⟨{12+8*j},false,1⟩" for a,j in m["inventory"]]
    return uses(["Program",*SDK[8:]])+f"""namespace Campaign
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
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

def order : List RollbackTrace.Event :=
  [.entered ⟨⟨7,0⟩,0,"_ZN7IntListD1Ev"⟩,.entered ⟨⟨4,0⟩,0,"_ZN9UniqueIntD1Ev"⟩,
    .entered ⟨⟨1,0⟩,0,"_ZN7IntListD1Ev"⟩]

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


def audit(y,wrong):
    controls=part(MODEL,"/-- error: no matching operation rule","end Theseus.Tests.MixedList")
    return uses(["Link","Witness","Lean"])+"""namespace Campaign
open Theseus Applications.Mixed Framework.Automatic Logic

section
variable {V : Class.Realization Chains.shape} {W : Class.Realization Owner.shape}
"""+controls+"""end

theorem staleKey : key ≠ Applications.Owner.field := by decide

def grouped : List RollbackTrace.Event :=
  [.entered ⟨⟨7,0⟩,0,"_ZN7IntListD1Ev"⟩,.entered ⟨⟨1,0⟩,0,"_ZN7IntListD1Ev"⟩,
    .entered ⟨⟨4,0⟩,0,"_ZN9UniqueIntD1Ev"⟩]

theorem rejectGrouping (o : Outcome) :
    ¬ RollbackTrace.Walk program .fixed (initial program) grouped (.final o) := by
  intro wrong
  exact (show grouped ≠ order by decide) (entered.unique wrong).1

"""+f"""theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {y} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ witness⟩

theorem wrongResult : ¬ VerifiedMain program (· = {wrong}) (fun _ => False) := by
  intro bad
  have h : Outcome.normal {y} = .normal {wrong} := VerifiedMain.only bad witness
  cases h

open Lean
"""+checks()+"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Applications.Mixed.ClassClients,`Theseus.Applications.Mixed.ClassLink,
    `Theseus.Tests.MixedList,`Theseus.Tests.MixedLink,`Theseus.Tests.MixedWitness]
  importBarrier [`Open] (old ++ [`Link,`Witness,`Theseus.Applications.ChainAPI,
    `Theseus.Applications.OwnerEnd,`Theseus.Applications.Mixed.ClassProviders])
  importBarrier [`Link] (old ++ [`Witness])
  importBarrier [`Witness] (old ++ [`Open,`Link,`Theseus.Applications.Mixed.ClassModels])
  let denied := [``witness,``disposal,``entered,``Theseus.run,``OutcomeOf,
    ``RollbackTrace.record,``AllocationTrace.record]
  audit "caller" [``caller]
    (denied ++ [``header,``firstStep,`Theseus.Applications.Nodes,`Theseus.Applications.Owner])
    [``program,``Together.provider,``Together.destroy,``Table.Destructor.sum,``Table.Destructor.all,
     ``Table.Inclusion.inl,``Table.Inclusion.inr,``Class.DefaultCtor,``Class.Query,
     ``Class.IntCall,``Run.normal]
  audit "linked" [``verified] denied
    [``linked,``caller,``aggregate,``chain,``construct,``observe,``destroy,``shift,
     ``owner,``Applications.Nodes.implementation,``Complete.verified]
  audit "witness" [``witness,``disposal,``entered] [``caller,``owner,``VerifiedMain]
    [``program,``Library.Execution.completed,``AllocationTrace.record_sound,``RollbackTrace.record_sound]
  audit "answer" [``exactResult] [] [``verified,``witness]
"""+reports(REPORTS["Checks"][1])+"end Campaign\n"


def generate(value):
    lib=library()
    c=lib.campaign.Case(FAMILY,*domain(value))
    m=oracle(value)
    y,=m["allowed"]
    wrong,=[x for x in m["answers"] if x!=y]
    roles=dict(Open=caller(y),Link=link(y),Witness=witness(m,y),Checks=audit(y,wrong))
    need(list(roles)==list(ORDER)[1:],"mixed role inventory")
    for name,text in roles.items():
        if name!="Checks":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"mixed reports")
    return lib.asdict(c),cpp(m),roles

NATIVE=[lists.NATIVE[0],lists.NATIVE[1]+" -Iexamples/library",
        "-- Declarations SHA256 6c253cac94d328352d61897b60a9dac3576e0215a4b4796ef6edcc3949127ff6"]
STALE_LABELS=tuple(CHECKS[2:5])
