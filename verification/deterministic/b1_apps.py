"""Supervised public applications and diagnostics. No launcher or acceptance verdict."""
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import re
import sys
from time import monotonic_ns
from types import SimpleNamespace as NS

ROOT = Path.cwd()
V = Path("verification/deterministic")
APP = V / "applications"
DIAG = Path("tests/framework/diagnostics")
COST = APP / "costs"
SELF = V / "b1_apps.py"
T = Path("tests/framework")
TOOL = "leanprover/lean4:v4.37.1"
PREFIX = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.1"
LEAN = PREFIX / "bin/lean"
KERNEL = PREFIX / "bin/leanchecker"
CLI = ROOT / ".lake/build/bin/theseus"
LIB = Path(".lake/build/lib/lean")
INSPECT = Path("scripts/ReplayInventory.lean")
CLOCK = Path("/usr/bin/time")
CHAIN = (ROOT/LIB, *(ROOT/".lake/packages"/p/LIB for p in ("iris/Iris","Qq","batteries")),
         PREFIX/"lib/lean")
SCHEMA = "theseus.b1-apps/1"
CASES = "award erase reverse queue growth unique tree failed-body search fifo combined".split()
ROWS = ["public", "diagnostic-test"]
MODULES = "AwardSite EraseSite ReverseSite QueueSite GrowthSite UniqueSite TreeSite FailedBody Search Fifo CombinedSite".split()
PAIRS = {"public":("single", "independent", ("explicit","opt-in"),
                    ["proof:paired-false-result","audit:hidden-implementation"],
                    ["operation","client","link","adequacy","witness"]),
         "diagnostic-test":("ordered","serial",("blinded","repair"),
                    ["report:wrong-site","report:conflated-cause","report:unsupported-as-refutation",
                     "report:excess-goals"], ["residual","parent"])}
PIN = "a4d496da844af3e27abfbfcf2fa54ecca0b779b312f7648d3f39c9153a9c5ced"
FROZEN = "09c98861f44a12543bd36da5768d7ab24e2ea8c131b6760f17b1e75c30b364d8"
INV = "tests.framework.invoke."
SUPPORT = "tests.framework.KernelDeps"
SITES = "tests.framework.diagnostics.Site"
FINAL = "AppProof"
PARENT = "DiagnosticAudit"
AXIOMS = {"propext","Quot.sound","Classical.choice"}


def need(x, reason):
    if not x:
        raise ValueError(reason)


def encode(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False).encode()


def digest(data):
    return sha256(data).hexdigest()


def key(x):
    return digest(encode(x))


def same(x, y, reason):
    need(encode(x)==encode(y),reason)


def parse(data):
    def unique(pairs):
        need(len(dict(pairs))==len(pairs),"duplicate keys")
        return dict(pairs)
    result = json.loads(data, object_pairs_hook=unique)
    encode(result)
    return result


def valid(h):
    return type(h) is str and re.fullmatch("[0-9a-f]{64}",h)


def direct(p):
    need(p.resolve(strict=True)==p and p.is_file() and p.stat().st_nlink==1,"indirect "+str(p))
    return p


def get(src, rel):
    data = direct(ROOT/rel).read_bytes()
    same(digest(data),src["files"][str(rel)]["sha256"],"changed source "+str(rel))
    return data


def row_keys(slots):
    expected = []
    for row,(protocol,lane,arms,controls,replay) in PAIRS.items():
        for case in CASES:
            for i,arm in enumerate(arms):
                identity = dict(row=row,case=case,protocol=protocol,arm=arm,order=i,trial=1,
                                size=None,history=None,edit=None,output="first")
                h = key(identity)
                expected.append("slot/"+h)
                s = slots[expected[-1]]
                same({k:s[k] for k in identity},identity,"application identity")
                same([s["slot"],s["controls"],s["replay"],s["lane"],s["condition"]],
                     [h,controls,replay,lane,None],"application policy")
    same([k for k,s in slots.items() if s["row"] in ROWS],expected,"public panel")
    return expected


def rows(slots):
    return [slots[k] for k in row_keys(slots)]


def cases(s):
    m = MODULES[CASES.index(s["case"])]
    return [m,"MovedSite"] if m=="AwardSite" else [m]


def targets(s):
    if s["row"]=="public":
        return [FINAL]
    return cases(s)+([PARENT] if s["arm"]=="repair" else [])


def file(m, ext=".lean"):
    return m.replace(".","/")+ext


def env(work):
    return dict(LEAN_PATH=os.pathsep.join(map(str,[work,*CHAIN])), LEAN_NUM_THREADS="1",
                ELAN_TOOLCHAIN=TOOL, PATH=str(PREFIX/"bin")+":/usr/bin:/bin", HOME=str(Path.home()),
                LC_ALL="C.UTF-8",TZ="UTC",CLANGXX="clang++-22",TMPDIR=str(work))


def bind(root,src,s):
    output = "apps-"+s["slot"]
    identity = dict(lane=s["lane"],revision=src["commit"],policy=key(s))
    return dict(output=output,keys=["slot/"+s["slot"]],condition=None,revision=src["commit"],
                lane=s["lane"],policy=key([identity]),env=env(root/output/"work"),
                argv=[str(KERNEL),"-v",*targets(s)])


def jobs(root,src,slots):
    need(root.is_absolute() and root.is_dir() and root.resolve(strict=True)==root
         and not root.is_relative_to(ROOT) and not re.search(r"[\s:\\{}]",str(root)),"output root")
    need(Path(__file__).resolve()==ROOT/SELF and sys.flags.isolated and sys.dont_write_bytecode,
         "use installed adapter under python3 -IB from source root")
    for rel in (SELF,APP/"diagnostics.py",APP/"diagnostics.json",APP/"diagnostic_parents.py",
                COST/"translations.json",COST/"spans.py",APP/"check.py",APP/"applications.json",
                V/"matrix/plan.json",V/"b1_coverage.py",V/"b1_order.py",INSPECT,
                DIAG/"DiagnosticAudit.lean","scripts/framework_measure.py"):
        get(src,rel)
    need(get(src,"lean-toolchain").decode().strip()==TOOL,"toolchain")
    return [bind(root,src,s) for s in rows(slots)]


def routes(slots,commands,reviewed):
    last=0
    for k,j in zip(row_keys(slots),commands,strict=True):
        r=reviewed[k]
        same([j["keys"],r["output"],r["ordinal"],r["command"]],[[k],j["output"],0,key(j)],"route")
        need(r["kind"] in ("driver","additional"),"public source route")
        if slots[k]["row"]=="diagnostic-test":
            need(type(r["wave"]) is int and r["wave"]>last,"diagnostic ordering")
            last=r["wave"]


def approved(release,snapshot,plan,review,pin,root):
    old=sys.path[:]
    try:
        sys.path.insert(0,str(ROOT/V))
        import b1_coverage as c
        need(Path(c.__file__).resolve()==ROOT/V/"b1_coverage.py","coverage path")
    finally:
        sys.path[:]=old
    reviewed=dict(c.check(release,snapshot,plan,review,pin)["final"])
    lock=c.read(review,pin)
    src=c.read(snapshot,lock["snapshot"])["source"]
    _,matrix,panel=c.policies()
    slots,_=c.inventory(matrix,panel,lock["decisions"])
    commands=jobs(root,src,slots)
    routes(slots,commands,reviewed)
    return src,slots,commands


def route(case,arm):
    """Fixed cuts. Caller and provider name actual, separately checked proof dependencies."""
    manual = arm=="explicit"
    need(arm in PAIRS["public"][2] and case in CASES,"unknown arm")
    def cut(roots,p,n,bad,proof,witness,caller,provider,forbid=None):
        return NS(imports=roots.split(), program=p, result=n, bad=bad, proof=proof, witness=witness,
                  caller=caller, provider=provider, forbid=forbid or [], shared=[])
    L, A = "Theseus.Library.", "Theseus.Applications."
    by_invocation = {
        "award":("Award",L+"Tutorial.program",42,39),
        "erase":("Erase","InvokeCases.erase",17,18),
        "queue":("Queue",L+"Queue.clientA",0,1),
        "unique":("Unique",L+"Unique.programB",20,10),
        "combined":("Combined","Pair.clientAB",7,8)}
    if not manual and case in by_invocation:
        mod,p,n,bad=by_invocation[case]
        ns="InvokeCases."+mod+("AB" if case=="combined" else "")+"."
        return cut(INV+"Audit"+mod,p,n,bad,ns+"verified",ns+"witness",ns+"caller",
                   ns+("installed" if case=="combined" else "body"))
    if case=="award":
        return cut(A+"Award "+A+"AwardClient "+L+"Tutorial.Witness",L+"Tutorial.program",42,39,
                   A+"awardCaller ("+A+"award (by constructor <;> first | rfl | decide))",
                   L+"Tutorial.witness",A+"awardCaller",A+"award")
    if case=="erase":
        return cut("ConditionsLoop "+INV+"Public Theseus.Library.Execution","InvokeCases.erase",17,18,
                   "InvokeCases.Public.erased Erase.clearAll",
                   "Theseus.Library.Execution.witness 400 (by decide +kernel)",
                   "InvokeCases.Public.erased","Erase.clearAll")
    if case=="queue":
        return cut(A+"QueueLink "+L+"Queue.Witness",L+"Queue.clientA",0,1,A+"Bounded.verifiedA",
                   L+"Queue.witnessA",L+"Queue.ClientA.caller",A+"Bounded.implementation")
    if case=="unique":
        return cut(A+"OwnerLaunch "+L+"Unique.Witness",L+"Unique.programB",20,10,
                   A+"Owning.Launch.verifiedB",L+"Unique.witnessB",A+"Owning.callerB",A+"Owner.implementation")
    if case=="combined":
        return cut("CombinedRealization CombinedWitness","Pair.clientAB",7,8,
                   "Combined.Install.verifiedAB","Combined.Reachable.ab",
                   "Combined.Native.clientAB","Combined.Install.specAB")
    if case=="reverse":
        return cut((A+"ChainLink" if manual else "ChainLink")+" "+L+"IntList.Witness",
                   L+"IntList.program",42,41,A+"Nodes.verified" if manual else "Theseus.Tests.ChainDescription.client",
                   L+"IntList.witness",L+"IntList.Client.verify",
                   A+"Nodes.implementation" if manual else "Theseus.Tests.ChainDescription.checked",
                   [L+"IntList.verified",L+"IntList.implementation"])
    if case=="tree":
        base="Theseus.Tests.Tree"
        other = "optIn" if manual else "implementation"
        return cut("TreeLink TreeWitness",base+"Input.program",3,4,
                   base+"Link."+("verified" if manual else "inferred"),base+"Witness.path",base+"Caller.caller",
                   base+"Body."+("implementation" if manual else "optIn"),[base+"Body."+other])
    if case=="growth":
        return cut((L+"Mini.ClientLink" if manual else "GrowthLink")+" "+L+"Mini.Witness",L+"Mini.program",
                   42,1,L+"Mini.clientVerified" if manual else "GrowthReplay.verified",
                   L+"Mini.witness",L+"Mini.Caller.verify" if manual else "GrowthReplay.runClient",
                   L+"Mini.implementation" if manual else "GrowthReplay.install")
    if case=="failed-body":
        return cut((A+"AbortBody" if manual else "CompositionAudit")+" "+A+"AbortWitness",L+"Recovery.body",24,25,
                   A+"Recovery.bodyFailure.main" if manual else "Composition.Audit.bodyMain",
                   A+"Recovery.bodyReached","Theseus.Framework.Failure.Verified.main",
                   A+"Recovery.bodyFailure" if manual else "Composition.failedBody")
    if case=="search":
        return cut((A+"SeekLink" if manual else "SeekClientLink")+" "+A+"SeekWitness",L+"Search.pointer",1,2,
                   (A+"SeekClient." if manual else "Theseus.Tests.SeekSchema.Client.")+"verifiedPointer",
                   A+"SeekClient.witnessPointer",A+"SeekClient.pointerCaller",
                   A+"Seek.implementation" if manual else "Theseus.Tests.SeekSchema.contract")
    ns="ProtocolCheck.ProtectedCompare."
    return cut("ProtocolProtectedCompare Theseus.Library.Concurrent.FifoWitness",
               L+"Concurrent.program",[0,1],2,ns+("explicitFifo" if manual else "generatedFifo"),
               None,"ProtocolCheck.QueueCheck.client",A+"Bounded.certified",
               [ns+("generatedFifo" if manual else "explicitFifo")])


def claim(r):
    """Restate the actual conclusion and refute a different result with its independent witness."""
    imports=list(dict.fromkeys([*r.imports,SUPPORT,"Theseus.Logic.Normal"]))
    text="".join("import "+m+"\n" for m in imports)
    text+="""
namespace Apps
open Lean Theseus Theseus.Logic
set_option maxHeartbeats 25000000
set_option maxRecDepth 32768
"""
    if r.witness:
        text+=f"""
theorem proved : VerifiedMain {r.program} (· = {r.result}) (fun _ => False) :=
  {r.proof}
theorem safe : NormalResult {r.program} {r.result} := proved.normal
theorem reach : OutcomeOf {r.program} (.normal {r.result}) :=
  {r.witness}
theorem result (o : Outcome) : OutcomeOf {r.program} o ↔ o = .normal {r.result} :=
  ⟨proved.only,fun eq => eq.symm ▸ reach⟩
theorem wrong : ¬ VerifiedMain {r.program} (· = {r.bad}) (fun _ => False) := by
  intro falseClaim
  exact (by decide : ({r.result} : Int) ≠ {r.bad}) (Outcome.normal.inj (falseClaim.only reach))
"""
    else:
        text+=f"""
open Theseus.Library.Concurrent Theseus.Library.Concurrent.FIFO
theorem proved : ProtocolCheck.ProtectedCompare.FifoClaim := {r.proof}
theorem safe {{h : Log Op Answer}} {{es : List Race.Event}} {{o : Outcome}}
    (path : Path program parallel (.boot (initial program)) (.finish h es (.final o))) :
    o = .normal 0 ∨ o = .normal 1 := by
  cases o with
  | normal z =>
    have range : 0 ≤ z ∧ z ≤ (1 : Int) := (proved.verified.outcome path).bounds
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> simp
  | fault | terminated => exact False.elim (proved.paths _ path).1.2
def observed (o : Outcome) :=
  ∃ h es, Path program parallel (.boot (initial program)) (.finish h es (.final o))
theorem reach : observed (.normal 0) ∧ observed (.normal 1) :=
  ⟨⟨_,Witness.zero⟩,⟨_,Witness.one⟩⟩
theorem result (o : Outcome) : observed o ↔ o = .normal 0 ∨ o = .normal 1 := by
  constructor
  · rintro ⟨_,_,path⟩
    exact safe path
  · rintro (rfl | rfl)
    · exact reach.1
    · exact reach.2
theorem wrong : ¬ observed (.normal 2) := by
  intro h
  rcases (result _).mp h with eq | eq
  · exact (by decide : (2 : Int) ≠ 0) (Outcome.normal.inj eq)
  · exact (by decide : (2 : Int) ≠ 1) (Outcome.normal.inj eq)
"""
    caller,provider=r.caller,r.provider
    extra="".join(",~~"+x for x in r.shared)
    blocked=",".join("~"+x for x in ["Apps.reach","Theseus.run","Theseus.initial_sound",*r.forbid])
    text+=f"""
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  Theseus.Tests.checkPass env [~~proved] [{blocked}] [~~{caller},~~{provider}{extra}]
  Theseus.Tests.checkPass env [~~{caller}] [~~{provider},{blocked}] []
  Theseus.Tests.checkPass env [~~safe] [~~reach] [~~proved]
  Theseus.Tests.checkPass env [~~reach] [~~proved,~~{caller},~~{provider}] []
  Theseus.Tests.checkPass env [~~result] [] [~~proved,~~reach]
  Theseus.Tests.checkPass env [~~wrong] [] [{("~~reach" if r.witness else "~~result")}]
  let denied ← try
    Theseus.Tests.checkPass env [~~proved] [~~{provider}] []
    pure false
  catch e =>
    pure ((← e.toMessageData.toString).contains "depends on forbidden")
  unless denied do throwError "installation accepted as open client"

#print axioms proved
#print axioms safe
#print axioms reach
#print axioms result
#print axioms wrong
end Apps
"""
    return text.replace("~",chr(96)).encode()


def mask(text):
    """Keep every newline and retained source byte offset, including after UTF-8 notation."""
    return re.sub(rb"[^\n]", b" ", text.encode()).decode()


def split_site(case,data,blind):
    """Project at the last local section. Keep source lines stable in the repair."""
    text=data.decode()
    opening,sep,tail=text.rpartition("\nsection\n")
    end="end Theseus.Tests.Diagnostics."+case["module"]
    marker="#cpp_probe_vc site :"
    need(sep and opening.count(marker)==2 and tail.count(marker)==1 and
         text.rstrip().endswith(end) and "theorem repaired" not in opening and
         "#print axioms" not in opening and "by cpp_apply_vc" in tail, "unreviewed diagnostic cut")
    if blind:
        hidden,finish,newline=(sep+tail).rpartition(end)
        return (opening+mask(hidden)+finish+newline).encode()
    # Remove the two complete probe commands only. Earlier scopes still close as in the source.
    pattern=r"^#cpp_probe_vc site : .*?(?=\n\S|\Z)"
    masked,n=re.subn(pattern,lambda m:mask(m[0]),opening,flags=re.M|re.S)
    need(n==2,"blind spans")
    return (masked+sep+tail).encode()


def parent_source(mods,raw):
    """Unchanged observer and literal calls. Select only the current task and its supplement."""
    lines=raw.decode().splitlines(keepends=True)
    imports=[s.split()[1] for s in lines if s.startswith("import ")]
    same(imports,MODULES+["MovedSite",SUPPORT],"observer imports")
    chosen=[]
    calls=[]
    for line in lines:
        if line.startswith("import ") and line.split()[1] not in [*mods,SUPPORT]:
            chosen.append(mask(line))
            continue
        if line.startswith("  audit "):
            m=line.split()[1].removeprefix(chr(96))
            if m not in mods:
                chosen.append(mask(line))
                continue
            calls.append(m)
        chosen.append(line)
    same(calls,mods,"observer cuts")
    return "".join(chosen).encode()


def readers(src):
    """Re-use only checkout code. Submitted output paths are never import roots."""
    old=sys.path[:]
    paths={"diagnostics":APP/"diagnostics.py","parents":APP/"diagnostic_parents.py",
           "spans":COST/"spans.py","meter":Path("scripts/framework_measure.py")}
    saved={n:sys.modules[n] for n in paths if n in sys.modules}
    try:
        for n,p in paths.items():
            get(src,p)
            spec=spec_from_file_location(n,ROOT/p)
            sys.modules[n]=m=module_from_spec(spec)
            spec.loader.exec_module(m)
        d,parents,spans,meter=(sys.modules[n] for n in paths)
        need(parents.d is d and parents.PARENTS==FROZEN and not os.environ.get("THESEUS_PROJECT"),
             "unreviewed parents")
        same(digest(get(src,DIAG/"DiagnosticAudit.lean")),parents.AUDIT,"parent reader")
        same(digest(get(src,"scripts/framework_measure.py")),parents.METER,"lexer")
        diagnoses=d.review()
        for f in parse(get(src,APP/"diagnostics.json"))["pins"]:
            get(src,f)
        raw=get(src,COST/"translations.json")
        same(digest(raw),PIN,"translations")
        table=parse(raw)
        for path,_,_,_,h in table["existing"]:
            same(digest(get(src,path)),h,"checked-in native program "+path)
        for p,h in table["sources"].items():
            same(digest(get(src,p)),h,"native input")
        # Reuse the static public interval reviews only. No public checker process.
        spans_by_file={}
        for name,expected in spans.REVIEW.items():
            data=get(src,COST/(name+"_spans.json"))
            same(digest(data),expected,"intervals")
            for f,entry in parse(data)["files"].items():
                need(f not in spans_by_file,"duplicate lexical assignment")
                spans_by_file[f]=entry
        return NS(d=d,parents=parents,meter=meter,diagnoses={x["module"]:x for x in diagnoses},
                  native=table,spans=spans_by_file)
    finally:
        sys.path[:]=old
        for name in paths:
            sys.modules.pop(name,None)
        sys.modules.update(saved)


def tokens(a,rel,data):
    lines=a.meter.strip_comments(data.decode(),Path(rel).suffix).split("\n")
    return [len(a.meter.WORD.findall(line)) for line in lines]


def priced(a,rel,data,role,case):
    amounts=tokens(a,rel,data)
    reviewed=Counter()
    if rel in a.spans:
        entry=a.spans[rel]
        same(entry["sha256"],digest(data),"span source "+rel)
        last=0
        for lo,hi,category,owners,_ in entry["rows"]:
            need(lo==last+1 and lo<=hi<=len(amounts),"span coverage")
            reviewed[category if case in owners else "other-task"]+=sum(amounts[lo-1:hi])
            last=hi
        same(last,len(data.decode().splitlines()),"span limit")
    else:
        reviewed["unassigned"]+=sum(amounts)
    same(sum(reviewed.values()),sum(amounts),"token reconciliation")
    return dict(path=rel,sha256=digest(data),bytes=len(data),tokens=sum(amounts),
                role=role,byCategory=dict(reviewed))


# Selected public declaration modules re-elaborated in addition to the complete test closure.
LOCAL = {
 "queue": "Theseus.Library.Queue.ClientA Theseus.Applications.QueueAPI",
 "unique": "Theseus.Applications.OwnerLaunchB Theseus.Applications.Owner",
 "growth": "Theseus.Library.Mini.Client Theseus.Library.Mini.Implementation",
 "reverse": "Theseus.Library.IntList.Client Theseus.Applications.ChainAPI",
 "search": "Theseus.Applications.SeekClient.Public Theseus.Applications.Seek.Implementation",
 "fifo": "Theseus.Applications.QueueParallel Theseus.Applications.QueueAPI",
}
FLAT = {
    "": "ConditionsLoop AccumulatorPublic Accumulator OwnerDestroy LinkedShift Transported AdvanceRegion Shift DestroyRegion TransportWitness TransportSource",
    "algorithms": "SeekClientLink SeekInstances SeekRuns SeekSchema",
    "clients": ("OwnerLifetime OwnerClient OwnerPublic AccumulatorClient CombinedBindings CombinedClient "
                "CombinedTotal CombinedMethods AccumulatorMethods OwnerInstall OwnerSingle OwnerProvider "
                "OwnerTransfer OwnerBindings AccumulatorLifetime CombinedDeclare CombinedFacts CombinedStart "
                "CombinedIssue CombinedRealization CombinedLinks CombinedOpen OwnerSafety OwnerComplete "
                "OwnerRecovery CombinedWitness"),
    "edits": "Replace Reset", "views":"ChainLink ChainDescription Chain",
    "lifetime": ("GrowthLink GrowthClient GrowthProvider GrowthActive GrowthPrefix GrowthOperation "
                 "CompositionAudit CompositionRuns CompositionExamples CompositionMode CompositionActive "
                 "CompositionControls CompositionWitness"),
    "protocol": "ProtocolProtectedCompare ProtocolCompare ProtocolLink ProtocolOpen",
    "tree": "TreeBody TreeCaller TreeLink TreeWitness",
}
PATHS={m:T/d/file(m) for d,ms in FLAT.items() for m in ms.split()}
PATHS["PairBindings"]=V/"pair/PairBindings.lean"


def build_plan(src,s,a):
    """Decide each import at its source. No search through supplied test object directories."""
    case=s["case"]
    generated,role={},{}
    required=set()
    if s["row"]=="public":
        r=route(case,s["arm"])
        other=route(case,"opt-in" if s["arm"]=="explicit" else "explicit")
        if case=="combined" and s["arm"]=="opt-in":
            # AuditCombined requires this operation. Only the old closed client
            # and its already linked answers are forbidden on this arm.
            r.shared.append(other.provider)
            r.forbid.extend([other.caller,"Combined.Install.completeAB"])
        elif r.provider!=other.provider:
            r.forbid.append(other.provider)
        if re.fullmatch(r"[a-zA-Z0-9_.]+",other.proof):
            r.forbid.append(other.proof)
        generated[FINAL]=claim(r)
        role[FINAL]="endpoint"
        required.update(r.imports)
        if s["arm"]=="explicit" or case in ("fifo","reverse"):
            required.update(LOCAL.get(case,"").split())
        if s["arm"]=="opt-in" and case=="reverse":
            # The structural proof imports the old link to obtain entry. Charge
            # the module and block its finished deployment in both proof cuts.
            required.add("Theseus.Library.IntList.Link")
        if s["arm"]=="opt-in" and case=="search":
            required.add("Theseus.Applications.SeekClient.Public")
    else:
        mods=cases(s)
        for name in mods:
            c=a.diagnoses[name]
            need(c["task"]==("moved" if name=="MovedSite" else case),"diagnostic identity")
            generated[name]=split_site(c,get(src,DIAG/file(name)),s["arm"]=="blinded")
            role[name]=s["arm"]
        if s["arm"]=="repair":
            generated[PARENT]=parent_source(mods,get(src,DIAG/file(PARENT)))
            role[PARENT]="parent"
    # The two Program modules have incompatible definitions. Only the comparison uses the root name.
    units={Path(u[0]).stem:u for u in a.native["units"] if not u[0].startswith("propagation/")}
    need(len(units)==18 and units["Program"][1]=="program","translation roles")
    units["Moved"]=["Moved.lean","Theseus.Tests.Diagnostics.shifted",
                    [str(DIAG/"moved.hpp")],["--library","--declarations"],None]
    outputs,translations,imports,prices,stack={}, {}, {}, {}, set()
    def add(m):
        if m in imports:
            return
        if m in units:
            translations[m]=units[m]
            imports[m]=[]
            return
        if m.split(".")[0] in ("Lean","Iris","Std","Init","Qq","Batteries"):
            return
        if m.split(".")[0]=="Theseus" and m not in required:
            return
        need(m not in stack and re.fullmatch(r"[A-Za-z0-9_.]+",m),"bad local import "+m)
        stack.add(m)
        if m in generated:
            data,rel=generated[m],"derived/"+file(m)
        else:
            if m in PATHS:
                rel=str(PATHS[m])
            else:
                need(m.startswith(("Theseus.",INV,"tests.framework.diagnostics.")) or
                     m in (SUPPORT,"tests.framework.AuditModules"),"unreviewed support "+m)
                rel=file(m)
            data=get(src,rel)
        deps=re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",data.decode(),re.M)
        need(deps and len(deps)==len(re.findall(r"^import\s",data.decode(),re.M)),"header "+m)
        for dep in deps:
            add(dep)
        imports[m]=deps
        outputs[file(m)]=data
        prices[m]=priced(a,rel,data,role.get(m,"source"),case)
        stack.remove(m)
    for t in targets(s):
        add(t)
    need(set(generated)<=set(imports),"disconnected source")
    need({m for m in required if m.startswith("Theseus.")}<=set(imports), "unused primary")
    return NS(s=s,trans=translations,inputs=outputs,order=list(imports),imports=imports,
              prices=prices,targets=targets(s))


def isolated(p):
    # Even if a local root is scheduled before its users, another compiled copy
    # in a search directory could satisfy an early import.
    for name in p.order:
        if not name.startswith("Theseus."):
            need(not any(os.path.lexists(d/file(name,".olean")) for d in CHAIN),"prior root "+name)


def specs(folder,job,p):
    work=folder/"work"
    def stage(name,cmd,artifact=None):
        argv=[CLOCK,"-f","%M","-o",folder/"logs"/(name+".rss"),*cmd]
        return dict(name=name,argv=list(map(str,argv)),env=job["env"],cwd=str(ROOT),
                    seconds=240,artifact=artifact)
    for m in p.order:
        if m in p.trans:
            _,name,paths,flags,_=p.trans[m]
            cli=[CLI,"import",paths[0],work/file(m),"--name",name,*flags]
            yield stage("write-"+m,[*cli,"--write"],file(m))
            yield stage("read-"+m,cli,file(m))
        obj=file(m,".olean")
        yield stage("compile-"+m,[LEAN,"-j1","-R",work,"-o",work/obj,work/file(m)],obj)
    for t in p.targets:
        yield stage("closure-"+t,[LEAN,"-j1","--run",ROOT/INSPECT,"--closure",t])
    support=[m for m in p.order if m not in p.targets]
    if support:
        yield stage("support",[KERNEL,"-v",*support])
    yield stage("kernel",job["argv"])


def native(src,p,m,work,out):
    _,name,files,flags,pin=p.trans[m]
    path=work/file(m)
    need(out==f"Checked {files[0]} as {name} in {path}\n".encode(),"import acknowledgement")
    data=direct(path).read_bytes()
    if pin:
        same(digest(data),pin,"generation "+m)
    labels=re.findall(r"^-- (\S+) SHA256 ([a-f0-9]{64})$",data.decode()[:4096],re.M)
    if flags:
        need(labels and labels[0][0]=="Declarations","missing metadata")
        labels=labels[1:]
    expected=[(f if flags else "Source",digest(get(src,f))) for f in files]
    same(labels,expected,"native label "+m)
    decls=re.findall(r"^def (\S+) : Theseus.Declarations ",data.decode(),re.M)
    same(decls,[name+"_declarations"] if "--declarations" in flags else [],"declarations")
    actual=re.findall(r"^def (\S+) : Theseus.Program :=$",data.decode(),re.M)
    same(actual,[name],"native definition")
    return data


def validate_tools(prepared):
    for tool in (CLI,LEAN,KERNEL,CLOCK,Path("/usr/bin/clang++-22")):
        same(digest(tool.resolve(strict=True).read_bytes()),prepared["tools"][str(tool)],"tool "+str(tool))


def setup(src,prepared):
    """A controller-authenticated SDK roster and preparation charge, once per series."""
    same(sorted(prepared),["commit","elapsedNs","modules","tools"],"preparation fields")
    same(prepared["commit"],src["commit"],"preparation revision")
    need(type(prepared["elapsedNs"]) is int and prepared["elapsedNs"]>0,"preparation charge")
    need(prepared["modules"],"empty SDK")
    for m,h in prepared["modules"].items():
        need(re.fullmatch(r"Theseus(?:\.[A-Za-z0-9_']+)*",m) and valid(h)
             and file(m) in src["files"],"unreviewed SDK "+m)
    validate_tools(prepared)


def closure(p,prepared,work,lines):
    paths={}
    for line in lines:
        name,target=line.split("\t")
        need(name not in paths and re.fullmatch(r"[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*",name),"module")
        path=Path(target)
        need(path.is_file() and path.resolve(strict=True)==path,"indirect object")
        rel=file(name,".olean")
        if name in p.order:
            need(path==work/rel,"shadowed local import")
        elif name.split(".")[0]=="Theseus":
            need(path==CHAIN[0]/rel,"SDK import root")
            same(digest(path.read_bytes()),prepared["modules"][name],"SDK drift "+name)
        else:
            need(name.split(".")[0] in ("Lean","Init","Std","Lake","Iris","Qq","Batteries") and
                 any(path==r/rel for r in CHAIN[1:]),"unexpected support "+name)
        paths[name]=target
    need("Init" in paths,"empty closure")
    return paths


def reports(data):
    required=["Apps."+n for n in ("proved","safe","reach","result","wrong")]
    result={}
    for name,line in zip(required,data.decode().splitlines(),strict=True):
        m=re.fullmatch(r"'([A-Za-z.]+)' depends on axioms: \[([A-Za-z., ]+)\]",line)
        need(m and m[1]==name,"missing endpoint "+name)
        used=m[2].split(", ")
        need(set(used)<=AXIOMS and len(set(used))==len(used),"unapproved axioms")
        result[name]=used
    return result


def diagnostic(a,s,m,log):
    c=a.diagnoses[m]
    blind=s["arm"]=="blinded"
    if blind:
        expected=[a.d.probe(c,cause,goal) for cause,goal in c["first"]]
    else:
        expected=[a.d.probe(c,"none",None)]
        for root in c["reports"]:
            n="Theseus.Tests.Diagnostics."+m+"."+root
            expected.append(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]".encode())
    need(log==b"\n".join(expected)+b"\n","different site, cause, residual, proof or status "+m)
    return dict(site=c["site"],rule=c["rule"],sha256=digest(log),raw=log.decode(),
                probes=[parse(x) for x in expected[:2 if blind else 1]])


def parents(a,src,s,data):
    result={}
    for m,line in zip(cases(s),data.splitlines(keepends=True),strict=True):
        c=a.diagnoses[m]
        proof=parse(line)
        same([proof[k] for k in ["part","parent","rule","site"]],
             [m,a.parents.ROOT+m+".repaired",c["rule"],c["site"]],"parent")
        text=get(src,DIAG/file(m)).decode()
        difference=a.parents.difference(text,[k for k,_ in c["first"]])
        result[m]=dict(restored=difference,tokens=len(a.meter.WORD.findall(difference+" →")),
                       registration=c["rule"],raw=line.decode())
    return result


def exact(folder,expected):
    seen=set()
    need(folder.resolve(strict=True)==folder and folder.is_dir(),"indirect folder")
    for p in folder.rglob("*"):
        need(not p.is_symlink(),"linked product")
        if not p.is_dir():
            direct(p)
            seen.add(str(p.relative_to(folder)))
    same(sorted(seen),sorted(expected),"product inventory")


def capture(folder,step,lo,hi,status):
    names=["logs/"+step["name"]+"."+e for e in ("stdout","stderr","rss")]
    if step["artifact"]:
        names.append("work/"+step["artifact"])
    return dict(step=step,startNs=lo,endNs=hi,exit=status,
                files={n:digest(direct(folder/n).read_bytes()) for n in names if os.path.lexists(folder/n)})


def gate(src,prepared,folder,p,a,step,record,prev,hi):
    start,end=record["startNs"],record["endNs"]
    name=step["name"]
    need(type(start) is type(end) is int and prev<=start<end<=hi and end-start<=240*10**9,"clock "+name)
    same(record,capture(folder,step,start,end,0),"failed or changed command "+name)
    need(len(record["files"])==3+bool(step["artifact"]),"missing evidence "+name)
    label,_,m=name.partition("-")
    stdout,stderr,rss=(direct(folder/"logs"/(name+"."+e)).read_bytes() for e in ("stdout","stderr","rss"))
    need(re.fullmatch(rb"[1-9][0-9]*\n",rss),"peak RSS "+name)
    need(not stderr and not re.search(rb"error:|uses .sorry.|sorryAx|Lean\.ofReduceBool",stdout),
         "bad diagnostics "+name)
    work=folder/"work"
    row=dict(elapsedNs=end-start,peakKiB=int(rss))
    if label in ("write","read"):
        data=native(src,p,m,work,stdout)
        row.update(generated=priced(a,"native/"+p.trans[m][0],data,"generated",p.s["case"]))
    elif label=="compile":
        path=direct(work/step["artifact"])
        with path.open("rb") as f:
            need(f.read(14)==b"olean\x04\x014.37.1\0","bad object "+m)
        row.update(objectBytes=path.stat().st_size)
        if m==FINAL:
            row.update(axioms=reports(stdout))
        elif m==PARENT:
            row.update(parents=parents(a,src,p.s,stdout))
        elif m in p.targets:
            row.update(site=diagnostic(a,p.s,m,stdout))
    elif label=="closure":
        paths=closure(p,prepared,work,stdout.decode().splitlines())
        need(m in paths,"missing import root "+m)
        sdk=sorted(m for m in paths if m not in p.order and m.split(".")[0]=="Theseus")
        row.update(paths=key(paths),size=len(paths),local=sorted(set(paths)&set(p.order)),sdk=sdk)
    else:
        need(name in ("support","kernel"),"unexpected command")
        modules=p.targets if name=="kernel" else [n for n in p.order if n not in p.targets]
        same(sorted(stdout.decode().splitlines()), sorted("replaying "+n for n in modules),"acknowledgments")
        row.update(replayed=modules)
    return row


def price(prices,metrics,total):
    tokens=Counter()
    for line in prices.values():
        tokens.update(line["byCategory"])
    paid=Counter()
    for job,m in metrics.items():
        role=job.split("-")[0]
        if role=="compile":
            mod=job.split("-")[1]
            role=prices[mod]["role"]
        paid[role]+=m["elapsedNs"]
    need(sum(paid.values())<=total,"overlapping stages")
    return dict(byCategory=dict(tokens),tokens=sum(tokens.values()),
                chargedNs=total,stageNs=dict(paid),outsideStagesNs=total-sum(paid.values()),
                peakKiB=max(m["peakKiB"] for m in metrics.values()),
                objectBytes=sum(m.get("objectBytes",0) for m in metrics.values()))


def evaluate(src,prepared,folder,job,p,a,records,lo,hi):
    need(type(lo) is type(hi) is int and 0<lo<hi,"attempt clock")
    files={"work/"+f for f in p.inputs}
    for f,data in p.inputs.items():
        need(direct(folder/"work"/f).read_bytes()==data,"input drift "+f)
    metrics={}
    prices=dict(p.prices)
    previous=lo
    for step,record in zip(specs(folder,job,p),records,strict=True):
        name=step["name"]
        need(name not in metrics,"duplicate command")
        g=gate(src,prepared,folder,p,a,step,record,previous,hi)
        metrics[name]=g
        files.update(record["files"])
        previous=record["endNs"]
        if name.startswith("read-"):
            m=name[5:]
            same(g["generated"],metrics["write-"+m]["generated"],"translation changed")
            prices[m]=g["generated"]
    reached={n for g in metrics.values() for n in g.get("local",[])}
    replayed=[n for g in metrics.values() for n in g.get("replayed",[])]
    same(sorted(reached),sorted(p.order),"local closure")
    same(sorted(replayed),sorted(p.order),"local replay")
    same(sorted(prices),sorted(p.order),"module costs")
    return dict(sources=prices,metrics=metrics,cost=price(prices,metrics,hi-lo)),files


def manifest(job,pin,prepared,lo,hi,records,view):
    return dict(schema=SCHEMA,review=pin,command=key(job),keys=job["keys"],setup=key(prepared),
                startNs=lo,endNs=hi,steps=records,view=view,acceptance=False)


def put(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def check_slot(root,src,slots,commands,pin,index):
    need(valid(pin) and type(index) is int and 0<=index<44,"binding")
    same(jobs(root,src,slots),commands,"command inventory")
    j=commands[index]
    return j,slots[j["keys"][0]]


def produce(root,src,slots,commands,pin,prepared,index,invoke,clock=monotonic_ns):
    """One separately authorized owner. The supervisor authenticates inputs and seals the stamp."""
    job,s=check_slot(root,src,slots,commands,pin,index)
    folder=root/job["output"]
    work,logs=folder/"work",folder/"logs"
    folder.mkdir(mode=0o700)
    lo=clock()
    records=[]
    pending=None
    try:
        setup(src,prepared)
        a=readers(src)
        p=build_plan(src,s,a)
        isolated(p)
        logs.mkdir()
        for f,data in p.inputs.items():
            put(work/f,data)
        for st in specs(folder,job,p):
            name=st["name"]
            if st["artifact"]:
                need(os.path.lexists(work/st["artifact"])==name.startswith("read-"),"prior artifact")
            start=clock()
            pending=dict(startNs=start,step=st)
            status=invoke(parse(encode(st)),logs/(name+".stdout"),logs/(name+".stderr"))
            end=clock()
            record=capture(folder,st,start,end,status)
            records.append(record)
            pending=None
            same(status,0,"failed command "+name)
            # Stop a changed native input before consuming it as Lean.
            if name.startswith(("read-","write-")):
                gate(src,prepared,folder,p,a,st,record,start,end)
        view,files=evaluate(src,prepared,folder,job,p,a,records,lo,clock())
        exact(folder,files)
        validate_tools(prepared)
        hi=clock()
        view["cost"]=price(view["sources"],view["metrics"],hi-lo)
        receipt=manifest(job,pin,prepared,lo,hi,records,view)
        path=folder/"receipt.json"
        put(path,encode(receipt)+b"\n")
        return dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(direct(path).read_bytes()))
    except Exception as exc:
        put(folder/"failed.json",encode(dict(command=key(job),review=pin,setup=key(prepared),
            startNs=lo,endNs=clock(),steps=records,pending=pending,error=type(exc).__name__))+b"\n")
        raise


def read_one(root,src,slots,commands,pin,prepared,index,stamp,a):
    job=commands[index]
    s=slots[job["keys"][0]]
    folder=root/job["output"]
    raw=direct(folder/"receipt.json").read_bytes()
    data=parse(raw)
    lo,hi=stamp["startNs"],stamp["endNs"]
    same(stamp,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(raw)),"external stamp")
    p=build_plan(src,s,a)
    isolated(p)
    view,files=evaluate(src,prepared,folder,job,p,a,data["steps"],lo,hi)
    expected=manifest(job,pin,prepared,lo,hi,data["steps"],view)
    need(raw==encode(expected)+b"\n","changed receipt")
    exact(folder,files|{"receipt.json"})
    same(digest(direct(folder/"receipt.json").read_bytes()),stamp["sha256"],"receipt drift")
    rec=dict(key=job["keys"][0],sha256=stamp["sha256"],case=s["case"],arm=s["arm"],
             startNs=lo,endNs=hi,**view)
    if s["row"]=="public":
        r=route(s["case"],s["arm"])
        rec.update(program=r.program,result=r.result,refuted=r.bad,consumer=r.caller,provider=r.provider,
                   used=r.proof)
    return rec


def check_reports(a,records):
    """Independent blinded and repaired outputs must reconstruct the entire pinned public panel."""
    logs={}
    parent={}
    last=0
    for row in records:
        need(last<=row["startNs"]<row["endNs"],"overlapping diagnostics")
        last=row["endNs"]
        for m in cases(row):
            entry=row["metrics"]["compile-"+m]["site"]
            data=entry["raw"].encode()
            same(digest(data),entry["sha256"],"probe bytes")
            if row["arm"]=="blinded":
                need(m not in logs,"reused blind probe")
                logs[m]=data
                for change in (dict(site="wrong"),dict(cause="closed"),dict(refutation=True),
                               dict(extraneous=1,residuals=2)):
                    first,rest=data.split(b"\n",1)
                    broken=dict(parse(first),**change)
                    mutant=json.dumps(broken,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()
                    try:
                        diagnostic(a,row,m,mutant+b"\n"+rest)
                    except ValueError:
                        continue
                    raise ValueError("accepted invalid report "+m)
            else:
                need(m in logs and m not in parent,"missing blind probe")
                logs[m]+=data
                parent[m]=row["metrics"]["compile-"+PARENT]["parents"][m]
    ordered=list(a.diagnoses)
    same(sorted(parent),sorted(ordered),"missing repairs")
    same(digest("".join(parent[m]["raw"] for m in ordered).encode()),FROZEN,"changed parent observations")
    reviewed=a.d.check(list(a.diagnoses.values()),{m+".log":logs[m] for m in ordered})
    return dict(observation=FROZEN,counts=reviewed["panelCounts"],mutations=4*len(logs),
                supplement=reviewed["supplement"])


def combine(a,slots,prepared,records):
    ids=row_keys(slots)
    same([r["key"] for r in records],ids,"owner order")
    need(len(set(x["sha256"] for x in records))==len(ids),"duplicate owner")
    pairs=[]
    for i,case in enumerate(CASES):
        first,second=records[2*i:2*i+2]
        for r,arm in zip([first,second],PAIRS["public"][2]):
            same([r["case"],r["arm"]],[case,arm],"crossed pair")
        same([first[k] for k in ("program","result","refuted")],
             [second[k] for k in ("program","result","refuted")],"crossed result")
        need(first["used"]!=second["used"],"same proof")
        pairs.append(dict(case=case,explicit=first["key"],optIn=second["key"],result=first["result"]))
    panel=check_reports(a,records[22:])
    elapsed=sum(r["cost"]["chargedNs"] for r in records)
    distinct={(u["path"],u["sha256"]):u["tokens"] for r in records for u in r["sources"].values()}
    sdk=sorted({m for r in records for g in r["metrics"].values() for m in g.get("sdk",[])})
    return dict(schema=SCHEMA,observations=records,pairs=pairs,diagnoses=panel,setupNs=prepared["elapsedNs"],
                ownerNs=elapsed,chargedNs=elapsed+prepared["elapsedNs"],distinctTokens=sum(distinct.values()),sdk=sdk,
                acceptance=False)


def check(root,src,slots,commands,pin,prepared,stamps):
    """Read-only, given an authenticated roster, preparation and 44 ordered stamps."""
    check_slot(root,src,slots,commands,pin,0)
    setup(src,prepared)
    a=readers(src)
    records=[read_one(root,src,slots,commands,pin,prepared,i,seal,a)
             for i,(_,seal) in enumerate(zip(commands,stamps,strict=True))]
    validate_tools(prepared)
    return combine(a,slots,prepared,records)
