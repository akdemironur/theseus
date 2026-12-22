"""Generate matched saturating debit checks with a concrete input and isolated judgments."""
import json
import re
import b1_mode_pure as common
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
BASE="tests/framework/specification/"
SELF=common.BASE+"b1_mode_specification.py"
MODE,FAMILY="specification","branch"
LOCAL=FLAGS=()
SEED=122115
SDK=["Theseus.Syntax","Theseus.Framework.SpecCheckMode","Theseus.Framework.Client",
     "Theseus.Library.Execution","Theseus.Framework.SpecCheckBranch","Theseus.Logic.Normal"]
FILES=[SELF,BASE+"DebitSource.lean",BASE+"DebitGood.lean","Theseus/Framework/SpecCheck.lean",
       "Theseus/Framework/Reference.lean",*(s.replace(".","/")+".lean" for s in SDK)]
ORDER=dict(Program=[],Facts=["Program"],Body=["Program","Facts"],Caller=["Program","Facts"],
           Link=["Program","Facts","Body","Caller"],Witness=["Program","Facts"],
           Audit=["Program","Facts","Body","Caller","Link","Witness"])
EDGES=[(s,n,k) for n,k in ((5,4),(4,4),(2,7),(20,1)) for s in range(4)]
SAMPLE_COUNT=256
NODES=500_000
SHAPES=list(range(4))
SHRINK=(3,20,7)
CHECKS=["stale-source","changed-declaration","contradiction","excluded","weakPermission","deadBranch",
        "changedPost","badSpecification","wrongWitness","permissionOnly","noInference","noPromotion",
        "noSpuriousDefect"]
REPORTS=dict(Facts=("Campaign",["selected","guardValue","legitimate"]),Body=("Campaign",["formula","effect"]),
             Caller=("Campaign",["caller"]),Link=("Campaign",["verified","safe","fixed"]),
             Witness=("Campaign",["paid","took","atGuard","noChoice"]),
             Audit=("Campaign",["positive","sameObservations","survived","exactResult",*CHECKS[2:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,
            shrink=SHRINK,checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,
            bodyClass="assisted",rows=["specification"],sampleCount=SAMPLE_COUNT,nodes=NODES,
            layout="branch, debit policy crossed with equivalent threshold spelling",
            mechanism="Theseus.Framework.SpecCheck.Checks",rule="Campaign.effect",
            caller="Campaign.caller",link="Campaign.verified",safety="Campaign.safe",
            witness="Campaign.paid",observation="Campaign.exactResult")


def domain(value):
    need(len(value)==3 and all(type(x) is int for x in value),"debit coordinates")
    s,n,k=value
    need(0<=s<=3 and 2<=n<=20 and 1<=k<=7,"outside debit fragment")
    return s,n,k


def oracle(value):
    """Fix both contracts and their separation on n before selecting code."""
    s,n,k=domain(value)
    alternative=(k-1 if k<=n else 1) if k>1 else 2
    expected=[max(0,n-amount) for amount in (k,alternative)]
    need(expected[0]!=expected[1],"indistinguishable cost change")
    changed=s>>1
    amount=(k,alternative)[changed]
    guard=amount+(s&1)
    return dict(inputs=[n],base=k,alternative=alternative,changed=bool(changed),
                equivalent=bool(s&1),amount=amount,guard=guard,taken=n<guard,weakReply=n,
                allowed=[expected[changed]],opposite=expected[1-changed],
                domain="nonnegative writable signed credit with two available slots")


def diversity(sample):
    models=[oracle(u) for u in sample]
    need({x[2] for x in sample}==set(range(1,8)) and
         {x["taken"] for x in models}=={False,True},"missing branch or amount")


def cpp(m):
    x,=m["inputs"]
    return f"""int debit(int& credit) {{
  if (credit < {m['guard']}) {{
    credit = 0;
  }} else {{
    credit = credit - {m['amount']};
  }}
  return credit;
}}

int main() {{
  int credit = {x};
  int remaining = debit(credit);
  return remaining;
}}
"""


def begin(modules):
    return uses(modules)+"""namespace Campaign
open Theseus Logic Framework.SpecCheck
"""


def end(role):
    return reports(REPORTS[role][1])+"end Campaign\n"


def facts(m):
    x,=m["inputs"]
    fee,guard=m["amount"],m["guard"]
    cmp,other=("<","cap ≤ n") if m["taken"] else ("≥","n < cap")
    chosen,wrong=("alternate","original") if m["changed"] else ("original","alternate")
    src=source(BASE+"DebitSource.lean")
    guard_src=source(BASE+"DebitGood.lean")
    entry=src[src.index("def fn :="):src.index("theorem selected :")].replace("def caller :=","def selectedCaller :=").replace("match caller.fn","match selectedCaller.fn")
    predicate=guard_src[guard_src.index("def limit :"):guard_src.index("theorem selectedLimit :")]
    return begin(["Program",SDK[1]])+f"""open Theseus.Framework

def policy (amount : Int) : Contract Int Int where
  intended n := 0 ≤ n
  resources n := Fits n ∧ (1 : Nat) + 2 ≤ 2^31
  pre n := 0 ≤ n
  feasible n y := Fits y ∧ 0 ≤ y ∧ y ≤ n
  post n y := y = max 0 (n - amount)
  observe n y := y = max 0 (n - amount)

def original := policy {m['base']}
def alternate := policy {m['alternative']}
def exactly := {chosen}
def opposite := {wrong}
def target (n : Int) := max 0 (n - {fee})
def impossible := {{ exactly with pre := fun n => {fee} ≤ n ∧ n < {fee} }}
def clipped := {{ exactly with pre := fun n => {x+1} ≤ n }}
def restricted := {{ exactly with pre := fun n => n {cmp} {guard} }}
def weak := {{ exactly with post := fun n y => 0 ≤ y ∧ y ≤ n }}
def outputs (n y : Int) := y = (if n < {guard} then 0 else n - {fee})

{entry}theorem selected : input = some {x} := rfl

{predicate}theorem guardValue : limit = some {guard} := rfl
def forbidden (n : Int) := ∃ cap, limit = some cap ∧ {other}

theorem legitimate : exactly.Legal {x} := by
  simp [Contract.Legal,exactly,{chosen},policy,Fits]
"""+end("Facts")


def body(m):
    fee,guard=m["amount"],m["guard"]
    return begin(["Facts",SDK[2]])+f"""
theorem formula (n : Int) (fit : Fits n) :
    cpp_ref program "debit" [n ↦ if n < {guard} then 0 else n - {fee}] returns
      (if n < {guard} then 0 else n - {fee}) := by
  cpp_verify

theorem effect (n : Int) (fit : Fits n) :
    cpp_ref program "debit" [n ↦ target n] returns (target n) := by
  have eq : target n = if n < {guard} then 0 else n - {fee} := by
    unfold target
    split <;> omega
  rw [eq]
  exact formula n fit
"""+end("Body")


def caller(y):
    return begin(["Facts",SDK[2]])+f"""
theorem caller (callee : ∀ n : Int, Fits n →
    cpp_ref program "debit" [n ↦ target n] returns (target n)) :
    VerifiedMain program (· = {y}) (fun _ => False) := by
  cpp_client
"""+end("Caller")


def link(y):
    return begin(["Body","Caller",SDK[5]])+f"""
theorem verified : VerifiedMain program (· = {y}) (fun _ => False) := caller effect

theorem safe : NormalResult program {y} := verified.normal

theorem fixed : Correct source exactly := by
  intro n z _ path
  have bound : input = some n := path.1
  have eq := Option.some.inj (bound.symm.trans selected)
  have found : z = {y} := Outcome.normal.inj (verified.only path.outcome)
  subst n z
  rfl
"""+end("Link")


def witness(m):
    x,=m["inputs"]
    y,=m["allowed"]
    bit=str(m["taken"]).lower()
    dead=str(not m["taken"]).lower()
    return begin(["Facts",SDK[3],SDK[4]])+f"""
set_option maxRecDepth 8192

theorem paid : source.Actual {x} {y} :=
  source.actualOfOutcome selected (fun _ => trivial)
    (Library.Execution.witness 160 (by decide +kernel))

theorem took : source.Took {bit} := sourceTook source {bit} 120 (by decide +kernel)

theorem atGuard : source.Reached {bit} {x} :=
  reachedSibling source {bit} {x} 120 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem noChoice : ¬source.Took {dead} :=
  noEdge source {dead} 1 160 (by decide +kernel)
"""+end("Witness")


def queries(m):
    x,=m["inputs"]
    y,=m["allowed"]
    dead=str(not m["taken"]).lower()
    return [
        ("contradiction","impossible","inconsistencyProved","inconsistent"),
        ("excluded","clipped","excludedInput",f"excluded {x} {x+1}"),
        ("weakPermission","weak","permissionOnly",f"permission {x} {x}"),
        ("positive","exactly","executionWitness",f"witness {x} {y}"),
        ("deadBranch","restricted","unreachableWithSibling",f"unreachable {dead} forbidden {x} {y}"),
        ("changedPost","opposite","contractCounterexample",f"counterexample {x} {y}"),
        ("sameObservations","exactly","equivalentObservations","equivalent outputs"),
        ("survived","exactly","survivedInput",f"survival {x} {y}")]


def prefix(role,text):
    if role!="Audit":
        return ""
    marker=re.findall(r"^-- debit plan (\d+) (\d+) (\d+)$",text,re.M)
    need(len(marker)==1,"missing debit coordinates")
    coords=domain(tuple(map(int,marker[0])))
    expected=queries(oracle(coords))
    return "".join(json.dumps(dict(checked=True,key="_Z5debitRi",site="case.cpp:2:7",
                 source="source",contract=c,status=tag,query="Test."+q,theorem="Campaign."+name),
                 sort_keys=True,separators=(",",":"))+"\n" for name,c,tag,q in expected)


def audit(value,m):
    shape,x,k=domain(value)
    y,=m["allowed"]
    current,mutant=("alternate","original") if m["changed"] else ("original","alternate")
    bit=str(m["taken"]).lower()
    proof=[
        "by cpp_spec [impossible]",
        f"by cpp_spec [clipped, exactly, {current}, policy, Fits]",
        f"by cpp_spec [weak, exactly, {current}, policy, Fits]",
        f"by cpp_spec [paid, exactly, {current}, policy, Fits]",
        f"""by
  refine ⟨?_,?_,?_,took,paid,Guard.lt {m["guard"]} rfl ?_ atGuard,noChoice⟩
  · intro n h
    simp [forbidden,guardValue,restricted] at *
    omega
  · cpp_spec [restricted, exactly, {current}, policy, Fits]
  · simp [forbidden,guardValue]
  · intro n
    simp [forbidden,guardValue]""",
        f"by cpp_spec [paid, opposite, {mutant}, policy, Fits]",
        f"""by
  intro n _ z
  change z = max 0 (n - {m['amount']}) ↔ z = (if n < {m['guard']} then 0 else n - {m['amount']})
  split <;> omega""",
        f"by cpp_spec [paid, exactly, {current}, policy, Fits]"]
    cmds="\n\n".join(f"cpp_check_spec {name} on source against {contract} checks (.{q}) := {term}"
                      for (name,contract,_,q),term in zip(queries(m),proof,strict=True))
    return begin(["Link","Witness","Lean"])+f"""open Lean
-- debit plan {shape} {x} {k}
{cmds}

theorem badSpecification : ¬Correct source opposite := refuted changedPost

theorem wrongWitness : ¬Checks source exactly (.witness {x} {x}) := by
  intro bad
  have eq : ({x} : Int) = {y} := bad.2.1
  contradiction

theorem permissionOnly : Checks source weak (.permission {x} {x}) ∧ ¬source.Actual {x} {x} := by
  refine ⟨weakPermission,fun path => ?_⟩
  have eq : ({x} : Int) = {y} := fixed {x} {x} legitimate path
  contradiction

theorem noInference :
    probe source.program source.site {bit} 0 (initial source.program) = false ∧
    source.Took {bit} := ⟨rfl,took⟩

theorem noPromotion :
    (Test.survival (I := Int) (O := Int) {x} {y}).status ≠ .contractCounterexample ∧
    (Test.permission (I := Int) (O := Int) {x} {x}).status ≠ .executionWitness := by decide

theorem noSpuriousDefect : ¬Checks source exactly (.counterexample {x} {y}) := by
  intro bad
  exact refuted bad fixed

example : Checks source exactly (.witness {x} {y}) := by
  fail_if_success exact Notice.unknownEquivalence
  fail_if_success exact Notice.timeout
  fail_if_success exact weakPermission
  exact positive

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {y} :=
  ⟨VerifiedMain.only verified,fun eq => eq.symm ▸ paid.outcome⟩
"""+checks()+"""
set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Caller] [`Link,`Body,`Witness,`Theseus.Framework.SpecCheckBranch,`Theseus.Library.Execution]
  importBarrier [`Body] [`Link,`Caller,`Witness,`Theseus.Framework.SpecCheckBranch,`Theseus.Library.Execution]
  importBarrier [`Witness] [`Body,`Caller,`Link,`Theseus.Framework.Client]
  let runs := [``paid,``took,``sourceTook,``probe,``run,``initial_sound,`Theseus.Library.Execution]
  audit "body" [``effect] (runs ++ [``verified,``caller]) [``formula,``Framework.Definition.refSpec]
  audit "caller" [``caller] (runs ++ [``verified,``formula,``effect]) [``program,``target]
  audit "universal" [``fixed] runs
    [``verified,``caller,``effect,``VerifiedMain.only,``selected,``program]
  audit "contract" [``contradiction,``excluded,``weakPermission,``wrongWitness,``permissionOnly,
    ``noSpuriousDefect,``noPromotion] runs
    [``impossible,``clipped,``weak,``fixed,``refuted,``Checks,``Test.status]
  audit "absence" [``noChoice] runs [``noEdge,``excludes_sound,``successors_complete,``program]
  audit "predicate" [``deadBranch] [``verified,``effect,``fixed]
    [``atGuard,``reachedSibling,``noChoice,``Source.threshold,``Guard.lt]
  audit "reachability" [``positive,``deadBranch,``noInference,``changedPost,``badSpecification]
    [``formula,``caller,``verified,``effect,``fixed] [``selected,``limit,``paid,``took,``sourceTook,
      ``probe,``Library.Execution.witness,``Source.actualOfOutcome,``refuted]
  audit "result" [``exactResult] [] [``verified,``paid]
"""+end("Audit")


def generate(value):
    lib=library()
    case=lib.campaign.Case(FAMILY,*domain(value))
    m=oracle(value)
    y,=m["allowed"]
    roles=dict(Facts=facts(m),Body=body(m),Caller=caller(y),Link=link(y),
               Witness=witness(m),Audit=audit(value,m))
    need(list(roles)==list(ORDER)[1:],"debit roles")
    for role,text in roles.items():
        if role!="Audit":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[role][1],"debit reports")
    return lib.asdict(case),cpp(m),roles
