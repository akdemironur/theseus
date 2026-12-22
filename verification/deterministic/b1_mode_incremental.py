"""Revalidate a checked first assignment inside a changed scalar body with a new return."""
import re
import b1_mode_pure as common
from b1_mode_search import checks, reports, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_incremental.py"
MODE,FAMILY="incremental","reference"
SEED=122114
EDGES=[(0,2,1),(1,6,7),(2,14,5),(3,20,7)]
SHAPES=common.SHAPES
SHRINK=common.SHRINK
SAMPLE_COUNT=96
NODES=500000
DOMAIN=common.domain
ORIGIN="Campaign.prior"
PREVIOUS="Facts"
SDK=["Theseus.Syntax","Theseus.Framework.Revalidate","Theseus.Framework.Reference",
     "Theseus.Framework.Client","Theseus.Logic.Normal","Theseus.Library.Execution"]
FILES=[SELF,*(x.replace(".","/")+".lean" for x in SDK),
       "Theseus/Logic/RefBody.lean","Theseus/Framework/Binding.lean","Theseus/Framework/Occurrence.lean"]
ORDER=dict(Program=[],Facts=[],Caller=["Program"],Body=["Facts"],
           Link=["Program","Facts","Body","Caller"],Witness=["Program"],
           Audit=["Program","Caller","Facts","Body","Link","Witness"])
CHECKS=["stale-source","changed-declaration","prior-stale-source","prior-changed-declaration",
        "cross-revision","rejectReordered","rejectPending","rejectFull","wrongResult"]
REPORTS=dict(Caller=("Campaign",["caller"]),Body=("Campaign",["retained","previousBody","previousMain"]),
             Link=("Campaign",["matchesNow","implementation","verified","safe"]),
             Witness=("Campaign",["witness"]),Audit=("Campaign",["exactResult",*CHECKS[5:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,shrink=SHRINK,
            checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
            rows=["reuse"],sampleCount=SAMPLE_COUNT,nodes=NODES,
            mechanism="Revalidate.Plan.Checked.use on first assignment",
            layout="two imports with unchanged assignment and edited return",priorRole=PREVIOUS,priorOrigin=ORIGIN,
            rule="Campaign.retained",caller="Campaign.caller",link="Campaign.verified",
            safety="Campaign.safe",witness="Campaign.witness",observation="Campaign.exactResult")
domain=DOMAIN


def cpp(value,before=False):
    s,n,k=domain(value)
    add=f"{k} + x" if s&1 else f"x + {k}"
    lines=["int f(int& x) {",f"  x = {add};"]
    if s&2:
        lines.append("  ++x;")
    lines.extend(["  return "+("x - 1" if before else "x")+";","}","int main() {",
                  f"  int x = {n};","  int a = f(x);","  return a + x;","}",""])
    return "\n".join(lines)


def oracle(value):
    s,n,k=domain(value)
    post=n+k+int(bool(s&2))
    src=cpp(value,True)
    need(src.replace("return x - 1;","return x;")==cpp(value),"one return edit")
    return dict(domain=f"Fits x and x+{post-n} <= 2147483647",inputs=[n],post=post,
                allowed=[2*post],previousAnswer=2*post-1,previousSource=src,
                unchanged=[0],changed=[1+int(bool(s&2))])


def diversity(sample):
    need(set(x[0] for x in sample)==set(SHAPES) and {x[2] for x in sample}==set(range(1,8)),
         "insufficient edit coverage")


def section(modules):
    return uses(modules)+"namespace Campaign\nopen Theseus Logic Framework\n"


def end(role):
    return reports(REPORTS[role][1])+"end Campaign\n"


def caller(delta,z):
    return section(["Program",SDK[3]])+f"""
theorem caller (spec : ∀ x : Int, Fits x ∧ x + {delta} ≤ 2147483647 →
    RefSpec program "f" x (x + {delta}) (x + {delta})) :
    VerifiedMain program (· = {z}) (fun _ => False) := by cpp_client
"""+end("Caller")


def body(s,k,delta,z):
    result=f"{k} + x" if s&1 else f"x + {k}"
    return section(["Facts",*SDK[1:4]])+"""
open Framework.Revalidate

def updateTask : Revalidate.Task :=
  ⟨``Source.Updates,[0],[(0,.write)],["live reference"],[.fall],0⟩
def wanted : Candidate := ⟨``Source.Updates.assign,updateTask,5,1⟩
def second : Candidate := ⟨``Source.Updates.block,updateTask,5,1⟩
def strategy : Revalidate.Policy := ⟨[wanted,second],[],2⟩

def route : Plan :=
  .both (.site (refName "f") 0 [0]) (.both (.call "f") (.search updateTask))

def parameter (p : Program) : Option (String × Ty) := do
  let place ← focus p (refName "f") 0 [0]
  let [a] := place.params | none
  guard a.isRef
  return (a.id,a.ty)

def world (p : Program) (x : Int) : World Int :=
  ⟨p,strategy,x,[parameter p]⟩

def receipt (x : Int) : Plan.Receipt Int route :=
  ⟨x,[parameter prior],route.capture (world prior x),
    (focus prior (refName "f") 0 [0],Binding.read prior "f",some wanted)⟩

"""+f"""def segment (x : Int) : Option Revalidate.Focus → Prop
  | some ⟨_,[⟨id,.int,true⟩],_,.stmt s⟩ => ∀ p : Program, Source.Updates p id x s ({result})
  | _ => False

def law : Plan.Law Int route where
  premise x := Fits x ∧ x + {delta} ≤ 2147483647
  result x a := segment x a.1 ∧ a.2.1.functions = [] ∧ a.2.2 = some wanted

theorem retained (x : Int) : Plan.Checked law (world prior x) (receipt x) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,⟨rfl,True.intro,rfl⟩,?_⟩
  · rintro b (eq : b ∈ [some ("d0",Ty.int)])
    rw [List.mem_singleton.mp eq]
    exact nofun
  · intro domain
    change law.result x (receipt x).answer
    obtain ⟨hx,room⟩ := (show Fits x ∧ x + {delta} ≤ 2147483647 from domain)
    refine ⟨?_,rfl,rfl⟩
    intro p
    apply Source.Updates.assign
    cpp_read
    all_goals cpp_range

theorem previousBody (x : Int) (domain : Fits x ∧ x + {delta} ≤ 2147483647) :
    RefSpec prior "f" x (x + {delta}) (x + {delta} - 1) := by
  have leaf : law.result x (receipt x).answer := (retained x).proof domain
  obtain ⟨hx,room⟩ := domain
  cpp_enter
  refine Source.Body.next (leaf.1 prior) ?_
  cpp_resume

private theorem previousCaller (spec : ∀ x : Int, Fits x ∧ x + {delta} ≤ 2147483647 →
    RefSpec prior "f" x (x + {delta}) (x + {delta} - 1)) :
    VerifiedMain prior (· = {z-1}) (fun _ => False) := by cpp_client

theorem previousMain : VerifiedMain prior (· = {z-1}) (fun _ => False) :=
  previousCaller previousBody
"""+end("Body")


def link(delta,z):
    return section(["Caller","Body",SDK[4]])+f"""
open Framework.Revalidate

theorem matchesNow (x : Int) : Plan.Matches (world program x) (receipt x) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  rintro b (eq : b ∈ [some ("d0",Ty.int)])
  rw [List.mem_singleton.mp eq]
  exact nofun

theorem implementation (x : Int) (domain : Fits x ∧ x + {delta} ≤ 2147483647) :
    RefSpec program "f" x (x + {delta}) (x + {delta}) := by
  obtain ⟨agrees,_,saved⟩ := (retained x).use (matchesNow x) domain
  have now : law.result x (route.resolve (world program x)) := by
    rw [agrees]
    exact saved
  obtain ⟨hx,room⟩ := domain
  cpp_enter
  refine Source.Body.next (now.1 program) ?_
  cpp_resume

theorem verified : VerifiedMain program (· = {z}) (fun _ => False) :=
  caller implementation

theorem safe : NormalResult program {z} := verified.normal
"""+end("Link")


def witness(z):
    return section(["Program",SDK[5]]).replace("open Theseus Logic Framework","open Theseus")+f"""
set_option maxRecDepth 32768
theorem witness : OutcomeOf program (.normal {z}) :=
  initial_sound (Library.Execution.completed 400 (by decide +kernel))
"""+end("Witness")


def audit(z):
    return section(["Link","Witness","Lean"])+"""
open Framework.Revalidate

def reversed (x : Int) : World Int :=
  {world program x with policy := {strategy with rules := [second,wanted]}}

theorem rejectReordered (x : Int) :
    ¬ Plan.Matches (reversed x) (receipt x) := by
  apply (retained x).invalidate
  intro eq
  have conflict : some second = some wanted :=
    congrArg (fun a : route.Answer => a.2.2) eq
  exact (by decide : some second ≠ some wanted) conflict

theorem rejectPending (x : Int) :
    ¬ Plan.Matches {world program x with substitution := [none]} (receipt x) :=
  fun h => h.fixed (.head _)

def oldCall (x : Int) : Plan.Receipt Int (.call (refName "f")) :=
  ⟨x,[parameter prior],Binding.read prior (refName "f"),Binding.read prior (refName "f")⟩

private def endsSub (entry : Binding.Read) : Bool :=
  match entry.functions with
  | [f] => match f.body with
    | .block ss => match ss.getLast? with
      | some (.ret (some (.binary _ "-" _ _))) => true
      | _ => false
    | _ => false
  | _ => false

theorem rejectFull (x : Int) : ¬ Plan.Matches (world program x) (oldCall x) := by
  intro yes
  have diff : false = true := congrArg endsSub yes.reads
  contradiction

"""+f"""theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {z} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ witness⟩

theorem wrongResult : ¬ VerifiedMain program (· = {z-1}) (fun _ => False) := by
  intro bad
  have h : Outcome.normal {z} = .normal {z-1} := VerifiedMain.only bad witness
  cases h

open Lean
"""+checks()+"""
set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Facts] [`Program,`Body,`Caller,`Witness,`Link]
  importBarrier [`Body] [`Program,`Caller,`Witness,`Link]
  importBarrier [`Caller] [`Facts,`Body,`Witness,`Link,`Theseus.Framework.Revalidate]
  importBarrier [`Link] [`Witness]
  importBarrier [`Witness] [`Facts,`Body,`Caller,`Link,`Theseus.Framework.Revalidate]
  let forbid := [``witness,``Theseus.run,``OutcomeOf]
  audit "prior" [``previousMain] (forbid ++ [``program,``implementation,``caller,``Plan.Checked.use])
    [``prior,``previousBody,``retained,``Source.Updates.assign,``Source.Body.next,``Source.Body.ret]
  audit "revalidated" [``implementation] (forbid ++ [``previousBody,``previousMain,``verified,``caller])
    [``retained,``matchesNow,``Plan.Checked.use,``Plan.Checked.revalidate,``Plan.coverage,
     ``program,``prior,``receipt,``Source.Updates.assign,``Source.Body.next,``Source.Body.ret,
     ``Binding.read,``Revalidate.focus,``RefSpec.prove]
  audit "caller" [``caller] (forbid ++ [``implementation,``prior,``retained,``receipt])
    [``program,``RefSpec,``VerifiedMain]
  audit "linked" [``verified] (forbid ++ [``previousBody,``previousMain]) [``caller,``implementation]
  audit "witness" [``witness] [``prior,``implementation,``VerifiedMain] [``program,``Library.Execution.completed]
  audit "answer" [``exactResult] [] [``verified,``witness]
"""+end("Audit")


def generate(value):
    lib=library()
    s,n,k=domain(value)
    c=lib.campaign.Case(FAMILY,s,n,k)
    delta=k+int(bool(s&2))
    z,=oracle(value)["allowed"]
    modules=dict(Caller=caller(delta,z),Body=body(s,k,delta,z),Link=link(delta,z),Witness=witness(z),Audit=audit(z))
    need(list(modules)==list(ORDER)[2:],"incremental roles")
    for name,text in modules.items():
        if name!="Audit":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"incremental reports")
    return lib.asdict(c),cpp(value),modules
