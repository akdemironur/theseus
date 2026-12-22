"""Emitter for ordinary for with continue, early return and reference or value binding."""
import re
import b1_mode_pure as common
import b1_mode_views as lists
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_lowering.py"
MODE,FAMILY="lowering","reference"
SEED=122113
BASE="tests/framework/lowering/"
HEADER=BASE+"loops.hpp"
LOCAL=(HEADER,BASE+"key.hpp")
FLAGS=("--link",HEADER)
IMPORT_FLAGS=("--declarations",)
EDGES=[(0,2,1),(1,4,1),(2,3,1),(3,6,2),(0,16,1),(0,17,1),(2,8,1)]
domain=common.domain


def oracle(value):
    s,n,k=domain(value)
    arg=(n+k-3)%9 if s&1 else n+k-3
    kind="find" if s&2 else "sum"
    total=0
    for i in range(6):
        if i==1:
            continue
        total+=i
        if (i==arg if s&2 else total>=arg):
            reply=i if s&2 else total
            break
    else:
        reply=6 if s&2 else total
    return dict(domain="one ordinary call with initialized int",operation=kind,inputs=[arg],allowed=[reply])


def cpp(m):
    x,=m["inputs"]
    lines=[f'#include "{HEADER}"',"","int main() {"]
    if m["operation"]=="find":
        lines+=["  SearchKey key;",f"  key.value = {x};","  return for_find(key);"]
    else:
        lines+=[f"  return for_sum({x});"]
    return "\n".join(lines+["}",""])

NATIVE=[*lists.NATIVE[:2],"-- Declarations SHA256 75df1f427bc6540c2d31ba515c984e6601841c063f3ae3c1894a96c58ab5110c"]
STALE_LABELS=("stale-header","stale-key")
PROJECT=BASE+"project.py"
TYPED="f19ea38e9f30fa7e7499e1ef8d64f240ca938cfc5452c4a44f5686ca9b739b73"
SAMPLE_COUNT=192
SHAPES=list(range(4))
SHRINK=common.SHRINK
NODES=20_000_000
UNITS=("Reflect","Profile","EntryStart","EntryProof","EntryReflect","EntryComplete",
       "Check","Select","EntryChecked","Witness","Controls")
SDK=["Theseus.Declarations","Theseus.Framework.Lower","Theseus.Framework.LowerProof",
     "Theseus.CoreRules","Theseus.Logic.GuardRules","Theseus.Framework.SelectionMode",
     "Theseus.Framework.LowerCheck","Theseus.Framework.LowerTarget","Theseus.Library.Execution",
     "Theseus.Framework.LowerScopes","Theseus.Framework.Algorithm","Theseus.Framework.Binding"]
FILES=[SELF,PROJECT,lists.SELF,*LOCAL,*(x.replace(".","/")+".lean" for x in SDK),
       *(BASE+x+".lean" for x in UNITS)]
ORDER=dict(Program=[],Caller=["Program"],Facts=[],Body=["Facts","Program"],
           Link=["Program","Facts","Body","Caller"],Witness=["Program"],
           Audit=["Program","Caller","Facts","Body","Link","Witness"])
NS="Theseus.Tests.Lowering"
CHECKS=["stale-source","changed-declaration",*STALE_LABELS,"unsupported-node","missing-cast",
        "sumSwapped","findSwapped","staleIncluded","staleLayout","omittedOrder",
        "castRejected","flatRejected","incrementRejected","wrongCost","wrongResult","staleCall"]
REPORTS=dict(Caller=("Campaign",["caller"]),Facts=(NS,["proposal"]),
             Body=(NS,["included","sumOK","findOK","sumDispatch","findDispatch"]),
             Link=(NS,["linked","checked","answers"]),Witness=("Campaign",["witness"]),
             Audit=(NS,["observed",*CHECKS[6:]]))
CONFIG=dict(mode=MODE,kind="source",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,shrink=SHRINK,
            checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
            rows=["binding","lowering"],sampleCount=SAMPLE_COUNT,nodes=NODES,flags=list(FLAGS),
            importFlags=list(IMPORT_FLAGS),mechanism="Typed + Certificate + Entry.complete",typed=TYPED,
            typedOrigin=PROJECT,typedInputs=list(LOCAL),
            layout="initialized key or scalar bound",rule=NS+".checked",caller="Campaign.caller",
            link=NS+".linked",safety=NS+".answers",witness="Campaign.witness",observation=NS+".observed")


def diversity(sample):
    choices=[oracle(v) for v in sample]
    need({(op,case) for m in choices for op in [m["operation"]]
          for case in [m["inputs"][0]>=6 if op=="find" else m["inputs"][0]>14]}==
         {(op,large) for op in ("sum","find") for large in (False,True)},"missing fall-through range")


def typed(t):
    """Reconstruct the independent typed input from Clang for the pinned common header."""
    import copy
    import json
    import runpy
    from hashlib import sha256
    project=runpy.run_path(str(common.ROOT/PROJECT))
    need([str(k) for k in project["INPUTS"]]==list(LOCAL),"typed source inventory")
    def sealed():
        for path,sha in project["INPUTS"].items():
            need(sha256(path.read_bytes()).hexdigest()==sha,"changed lowering input")
    sealed()
    clang=project["CLANG"]
    need(t.run("clang-version",[clang,"--version"]).splitlines()[0]==project["PIN"],"clang identity")
    raw=t.run("typed-tree",[clang,"-x","c++","--target=x86_64-pc-linux-gnu",
              "-std=c++20","-pedantic-errors","-ffp-contract=off","-fno-color-diagnostics",
              "-Wno-pragma-once-outside-header","-I"+str(project["HERE"].resolve()),"-fsyntax-only","-Xclang","-ast-dump=json",
              "--",project["LOOPS"].resolve()])
    tree=json.loads(raw)
    projection=project["Typed"](tree)
    lean=projection.lean()
    nodes=json.dumps(projection.nodes,sort_keys=True,indent=2)+"\n"
    need(sha256(lean.encode()).hexdigest()==TYPED==project["NORMALIZED"]["LowerTyped.lean"]
         and sha256(nodes.encode()).hexdigest()==project["NORMALIZED"]["nodes.json"],"typed projection")
    t.material(t.folder/"typed.lean",lean)
    t.material(t.folder/"nodes.json",nodes)
    for label,path,kind in (("unsupported-node",[1,1,4,1,1],"BreakStmt"),
                            ("missing-cast",[1,1,2,0],"DeclRefExpr")):
        bad=copy.deepcopy(tree)
        node=[n for n in bad["inner"] if not n.get("isImplicit")][1]
        for j in path:
            node=node["inner"][j]
        if label=="unsupported-node":
            node["kind"]=kind
        else:
            child,=node["inner"]
            node.clear()
            node.update(child)
        try:
            project["Typed"](bad).lean()
        except ValueError as exc:
            need(str(exc).startswith("unsupported node "+kind),"unrelated rejection")
            t.put(t.folder/(label+".json"),dict(path=path,reason=str(exc)))
        else:
            raise ValueError(label+" accepted")
    sealed()
    return lean


def intervals(m):
    """Distances to each comparison and the two possible terminal steps."""
    kind=m["operation"]
    n,=m["inputs"]
    find=kind=="find"
    ns=[6 if find else 10]
    total=0
    for i in range(6):
        if i==1:
            ns.extend([14,20])
            continue
        total+=i
        ns.extend([14,8 if find else 16])
        if (i==n if find else total>=n):
            last=31 if find else 29
            break
        ns.append(19 if find else 17)
    else:
        last=17 if find else 19
    return ns,last,sum(ns)+len(ns)+last+1


def unit(name,start=None,end=None):
    need(name in UNITS,"unknown lowering input")
    raw=source(BASE+name+".lean")
    if start:
        need(raw.count(start)==1,"lowering cut "+start)
        raw=raw[raw.index(start):]
    if end:
        need(raw.count(end)==1,"lowering end "+end)
        raw=raw[:raw.index(end)]
    return re.sub(r"^(?:import [\w.]+|#print axioms \S+)\n","",raw,flags=re.M)+"\n"


def facts(text,m):
    from hashlib import sha256
    need(sha256(text.encode()).hexdigest()==TYPED,"unreviewed typed input")
    op=m["operation"]
    x,=m["inputs"]
    z,=m["allowed"]
    ns,last,k=intervals(m)
    store="findStore (.num "+str(x)+")" if op=="find" else "sumStore "+str(x)
    return (uses(SDK[1:5])+text.removeprefix("import Theseus.Framework.Lower\n")+
        unit("Reflect")+unit("Profile")+"""
namespace Theseus.Tests.Lowering
open Framework Framework.Lower
open scoped Logic.Guard
"""+unit("Witness","def numBlock","theorem callFind")+
        f"""set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
theorem proposal : Profile ({op}.entry ({store})) (.normal {z}) {k} {k} := by
  refine Profile.checked {ns} {last} {last} ?_
  simp only [Profile.Checks]
  repeat' first | guard_eq | apply And.intro
"""+reports(REPORTS["Facts"][1])+"end Theseus.Tests.Lowering\n")


def body():
    return (uses(["Program","Facts",*SDK[5:8]])+
        "".join(unit(n) for n in ("EntryStart","EntryProof","EntryReflect","EntryComplete"))+
        """namespace Theseus.Tests.Lowering
open Framework Framework.Lower Framework.Lower.Entry Campaign

"""+unit("Select","def sumDef","end Theseus.Tests.Lowering")+
        unit("Check","def sumRow","def sumCondition")+
        unit("EntryChecked","private theorem checkedDispatch","theorem sumFromCall")+
        reports(REPORTS["Body"][1])+"end Theseus.Tests.Lowering\n")


def callsite(m):
    return ("_Z8for_findR9SearchKey","case.cpp:6:10") if m["operation"]=="find" else ("_Z7for_sumi","case.cpp:4:10")


def caller(m):
    name,site=callsite(m)
    x,=m["inputs"]
    return uses(["Program"])+"""namespace Campaign
open Theseus

def readCall : Stmt → Option (String × String × Int)
  | .block [.ret (some (.call i key [.lit _ v]))] => some (key,i.atLoc,v)
  | .block [.seq [.decl a (.construct _ "" [])],
            .eval (.binary _ "=" (.member _ (.var _ recv) field) (.lit _ v)),
            .ret (some (.call i key [.var _ actual]))] =>
    if a.id == recv && recv == actual && field == "d7" then some (key,i.atLoc,v) else none
  | _ => none

def request := (program.funcs.find? (·.name == "main")).bind (fun f => readCall f.body)

"""+f"""theorem caller : request = some ("{name}","{site}",{x}) := rfl
"""+reports(REPORTS["Caller"][1])+"end Campaign\n"


def link(m):
    op=m["operation"]
    x,=m["inputs"]
    z,=m["allowed"]
    name,site=callsite(m)
    k=intervals(m)[2]+1
    def args(v):
        return ("(findArg ⟨1,0⟩) (findCaller (.num "+str(v)+"))" if op=="find" else "(sumArg "+str(v)+") {}")
    flat="(by simp [Flat,findCaller])" if op=="find" else "(by simp [Flat])"
    return uses(["Caller","Body"])+f"""namespace Theseus.Tests.Lowering
open Framework Framework.Lower Framework.Lower.Entry Campaign

def Result : Option (String × String × Int) → Prop
  | some (key,site,x) => key = {op}.key ∧ Complete program site {args('x')} (.normal {z}) {k} {k}
  | none => False

theorem linked : Result request := by
  rw [caller]
  exact ⟨rfl,complete {op}Dispatch rfl {flat} proposal⟩

theorem checked : Complete program "{site}" {args(x)} (.normal {z}) {k} {k} := by
  have claim := linked
  rw [caller] at claim
  exact claim.2

theorem answers (n : Nat) (o : Outcome) :
    Steps program .all n (call "{site}" {args(x)}) (.final o) ↔ o = .normal {z} ∧ n = {k} := by
  simpa only [or_self] using checked.results n o

"""+reports(REPORTS["Link"][1])+"end Theseus.Tests.Lowering\n"


def witness(z):
    return uses(["Program",SDK[8]])+f"""namespace Campaign
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem witness : OutcomeOf program (.normal {z}) :=
  initial_sound (Library.Execution.completed 2000 (by decide +kernel))
"""+reports(REPORTS["Witness"][1])+"end Campaign\n"


def audit(m):
    op=m["operation"]
    x,=m["inputs"]
    z,=m["allowed"]
    name,site=callsite(m)
    k=intervals(m)[2]+1
    actual="(findArg ⟨1,0⟩) (findCaller (.num "+str(x)+"))" if op=="find" else "(sumArg "+str(x)+") {}"
    start=f'(call "{site}" {actual})'
    return uses(["Link","Witness","Lean"])+"""namespace Theseus.Tests.Lowering
open Framework Framework.Lower Framework.Lower.Entry Campaign

"""+unit("Controls","def swapped","/-- The return value is already stored")+f"""
theorem staleCall : request ≠ some ("{name}","{site}",{x+1}) := by
  rw [caller]
  decide

theorem wrongCost : ¬ Steps program .all {k-1} {start} (.final (.normal {z})) :=
  fun bad => (show {k-1} ≠ {k} by decide) ((answers _ _).mp bad).2

theorem wrongResult (n : Nat) : ¬ Steps program .all n {start} (.final (.normal {z+1})) := by
  intro bad
  have h := ((answers _ _).mp bad).1
  cases h

theorem observed : OutcomeOf program (.normal {z}) ∧
    Steps program .all {k} {start} (.final (.normal {z})) :=
  ⟨witness,(answers _ _).mpr ⟨rfl,rfl⟩⟩

open Lean
"""+checks()+f"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`LowerSource,`LowerTyped,`tests.framework.lowering.Check,`tests.framework.lowering.SymbolicComplete]
  importBarrier [`Facts] (old ++ [`Program,`Caller,`Body,`Witness,`Link])
  importBarrier [`Caller] (old ++ [`Facts,`Body,`Witness,`Link])
  importBarrier [`Link] (old ++ [`Witness])
  importBarrier [`Witness] (old ++ [`Facts,`Link,`Caller,`Body])
  audit "source" [``proposal] [``program,``witness,``Theseus.run] [``{op},``Profile.checked,``Profile.finish]
  audit "bound call" [``answers] [``witness,``Theseus.run,``OutcomeOf,``observed]
    [``program,``caller,``proposal,``{op}OK,``{op}Dispatch,``{op}Selection,``linked,``checked,
     ``Entry.complete,``Entry.steps_iff,``Entry.simulate,``Entry.reflect,``Prefix.reflect,``Certificate.selected]
  audit "witness" [``witness] [``proposal,``caller,``linked] [``program,``Library.Execution.completed]
  audit "observation" [``observed] [] [``answers,``witness]
"""+reports(REPORTS["Audit"][1])+"end Theseus.Tests.Lowering\n"


# For static shape previews and the generator gate only. Actual generation receives
# the independently projected text from this stage's recorded Clang JSON tree.
PREVIEW = """import Theseus.Framework.Lower
open Theseus.Framework.Lower
namespace Theseus.Tests.Lowering
def sum : Fn := ⟨"_Z7for_sumi", ⟨"d0", "_Z7for_sumi", [0]⟩, false, (some ⟨⟨"d1", "_Z7for_sumi", [1, 0, 0]⟩, (.literal "tests/framework/lowering/loops.hpp:5:17" 0)⟩), ⟨⟨⟨"d2", "_Z7for_sumi", [1, 1, 0, 0]⟩, (.literal "tests/framework/lowering/loops.hpp:6:18" 0)⟩, ⟨"tests/framework/lowering/loops.hpp:6:21", .lt, (.load "tests/framework/lowering/loops.hpp:6:21" (.localInt ⟨"tests/framework/lowering/loops.hpp:6:21", ⟨"d2", "_Z7for_sumi", [1, 1, 0, 0]⟩⟩)), (.literal "tests/framework/lowering/loops.hpp:6:25" 6)⟩, ⟨"tests/framework/lowering/loops.hpp:6:28", ⟨"tests/framework/lowering/loops.hpp:6:30", ⟨"d2", "_Z7for_sumi", [1, 1, 0, 0]⟩⟩⟩, ⟨⟨"d3", "_Z7for_sumi", [1, 1, 4, 0, 0]⟩, (.load "tests/framework/lowering/loops.hpp:7:20" (.localInt ⟨"tests/framework/lowering/loops.hpp:7:20", ⟨"d2", "_Z7for_sumi", [1, 1, 0, 0]⟩⟩))⟩, ⟨"tests/framework/lowering/loops.hpp:8:13", .eq, (.load "tests/framework/lowering/loops.hpp:8:13" (.localInt ⟨"tests/framework/lowering/loops.hpp:8:13", ⟨"d3", "_Z7for_sumi", [1, 1, 4, 0, 0]⟩⟩)), (.literal "tests/framework/lowering/loops.hpp:8:21" 1)⟩, (some ⟨"tests/framework/lowering/loops.hpp:9:9", ⟨"tests/framework/lowering/loops.hpp:9:9", ⟨"d1", "_Z7for_sumi", [1, 0, 0]⟩⟩, (.load "tests/framework/lowering/loops.hpp:9:18" (.localInt ⟨"tests/framework/lowering/loops.hpp:9:18", ⟨"d3", "_Z7for_sumi", [1, 1, 4, 0, 0]⟩⟩))⟩), ⟨"tests/framework/lowering/loops.hpp:10:13", .ge, (.load "tests/framework/lowering/loops.hpp:10:13" (.localInt ⟨"tests/framework/lowering/loops.hpp:10:13", ⟨"d1", "_Z7for_sumi", [1, 0, 0]⟩⟩)), (.load "tests/framework/lowering/loops.hpp:10:22" (.localInt ⟨"tests/framework/lowering/loops.hpp:10:22", ⟨"d0", "_Z7for_sumi", [0]⟩⟩))⟩, (.load "tests/framework/lowering/loops.hpp:10:36" (.localInt ⟨"tests/framework/lowering/loops.hpp:10:36", ⟨"d1", "_Z7for_sumi", [1, 0, 0]⟩⟩))⟩, (.load "tests/framework/lowering/loops.hpp:12:12" (.localInt ⟨"tests/framework/lowering/loops.hpp:12:12", ⟨"d1", "_Z7for_sumi", [1, 0, 0]⟩⟩))⟩
def find : Fn := ⟨"_Z8for_findR9SearchKey", ⟨"d4", "_Z8for_findR9SearchKey", [0]⟩, true, none, ⟨⟨⟨"d5", "_Z8for_findR9SearchKey", [1, 0, 0, 0]⟩, (.literal "tests/framework/lowering/loops.hpp:16:18" 0)⟩, ⟨"tests/framework/lowering/loops.hpp:16:21", .lt, (.load "tests/framework/lowering/loops.hpp:16:21" (.localInt ⟨"tests/framework/lowering/loops.hpp:16:21", ⟨"d5", "_Z8for_findR9SearchKey", [1, 0, 0, 0]⟩⟩)), (.literal "tests/framework/lowering/loops.hpp:16:25" 6)⟩, ⟨"tests/framework/lowering/loops.hpp:16:28", ⟨"tests/framework/lowering/loops.hpp:16:30", ⟨"d5", "_Z8for_findR9SearchKey", [1, 0, 0, 0]⟩⟩⟩, ⟨⟨"d6", "_Z8for_findR9SearchKey", [1, 0, 4, 0, 0]⟩, (.load "tests/framework/lowering/loops.hpp:17:25" (.localInt ⟨"tests/framework/lowering/loops.hpp:17:25", ⟨"d5", "_Z8for_findR9SearchKey", [1, 0, 0, 0]⟩⟩))⟩, ⟨"tests/framework/lowering/loops.hpp:18:13", .eq, (.load "tests/framework/lowering/loops.hpp:18:13" (.localInt ⟨"tests/framework/lowering/loops.hpp:18:13", ⟨"d6", "_Z8for_findR9SearchKey", [1, 0, 4, 0, 0]⟩⟩)), (.literal "tests/framework/lowering/loops.hpp:18:26" 1)⟩, none, ⟨"tests/framework/lowering/loops.hpp:19:13", .eq, (.load "tests/framework/lowering/loops.hpp:19:13" (.localInt ⟨"tests/framework/lowering/loops.hpp:19:13", ⟨"d6", "_Z8for_findR9SearchKey", [1, 0, 4, 0, 0]⟩⟩)), (.load "tests/framework/lowering/loops.hpp:19:26" (.field "tests/framework/lowering/loops.hpp:19:26" ⟨"tests/framework/lowering/loops.hpp:19:26", ⟨"d4", "_Z8for_findR9SearchKey", [0]⟩⟩ ⟨"d7", "SearchKey", [1]⟩))⟩, (.load "tests/framework/lowering/loops.hpp:19:44" (.localInt ⟨"tests/framework/lowering/loops.hpp:19:44", ⟨"d6", "_Z8for_findR9SearchKey", [1, 0, 4, 0, 0]⟩⟩))⟩, (.literal "tests/framework/lowering/loops.hpp:21:12" 6)⟩
def field : Binder := ⟨"d7", "SearchKey", [1]⟩
end Theseus.Tests.Lowering
"""


def generate(value,text=PREVIEW):
    from hashlib import sha256
    need(text==PREVIEW and sha256(text.encode()).hexdigest()==TYPED,"mixed typed origin")
    lib=library()
    c=lib.campaign.Case(FAMILY,*domain(value))
    m=oracle(value)
    modules=dict(Caller=caller(m),Facts=facts(text,m),Body=body(),Link=link(m),
                 Witness=witness(m["allowed"][0]),Audit=audit(m))
    need(list(modules)==list(ORDER)[1:],"lowering roles")
    for name,code in modules.items():
        if name!="Audit":
            lib.campaign.screen(code)
        need(re.findall(r"^#print axioms (\S+)$",code,re.M)==REPORTS[name][1],"lowering reports")
    return lib.asdict(c),cpp(m),modules
