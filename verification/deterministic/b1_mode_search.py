"""Search transfer properties over Ephyra's public (shape, cells, query) triples."""
from pathlib import Path
import re
import b1_mode_pure as support

need = support.need
SELF = support.BASE+"b1_mode_search.py"
HEADER = "examples/library/search.hpp"
SELECT = "examples/library/search_selection.cpp"
LIBRARY = "Theseus/Library/Search/Library.lean"
SDK = ["Theseus.Syntax", "Theseus.Applications.SeekClient.Interface",
       "Theseus.Library.Execution", "Theseus.Logic.Normal", "Theseus.Framework.SelectionMode"]
SOURCE = "tests/framework/"
LOAN = SOURCE+"synthesis/links/ScanPublic.lean"
JOINT = SOURCE+"JointLoop.lean"
SEEK = [SOURCE+"algorithms/Seek"+x+".lean" for x in ("Schema","Runs","Instances")]
ORDER = dict(Program=[], Caller=["Program"], Link=["Program","Caller"], Witness=["Program"],
             Audit=["Program","Caller","Link"], Final=["Program","Caller","Link","Witness","Audit"])
SHARED = ["selected","site","lookup","position","wrongPosition","answer","charged","wrongKind","wrongMode","stale","wrongSlots"]
PRINTS = dict(Caller=("Campaign",["caller"]), Witness=("Campaign",["witness"]),
              Audit=("Campaign",["linked","implementation","verified","safe",*SHARED]),
              Final=("Campaign",["exactResult","wrongResult"]))
EDGES = [(0,0,12),(1,0,2),(2,0,9),(3,228,104),(4,1,27),(5,1,7),(6,228,79),(7,228,79)]
EXTRA = [(3,85,34),(3,228,12),(3,228,39)]  # duplicate hit, empty interior, miss with key in left frame
OPEN = "namespace Campaign\nopen Theseus Theseus.Logic Theseus.Library.Search\n"
END = "end Campaign\n"


def source(path):
    return (support.ROOT/path).read_text()


def combine(modules):
    """Splice unmodified public declarations. Drop only prior local imports."""
    seen,imports,bodies = set(),[],[]
    for path in modules:
        data = source(path)
        for dep in re.findall(r"^import ([\w.]+)$",data,re.M):
            if dep in seen:
                continue
            need(dep.startswith("Theseus."),"unregistered import "+dep)
            if dep not in imports:
                imports.append(dep)
        body = re.sub(r"\A(?:import [\w.]+\n)+","",data)
        need("import " not in body, "incomplete import projection")
        seen.add(Path(path).stem)
        bodies.append(body+("end\n" if path in (JOINT,LOAN) else ""))
    return imports,"\n".join(bodies)


def uses(names):
    return "".join(f"import {name}\n" for name in names)+"\n"


def reports(names):
    return "\n"+"".join(f"#print axioms {name}\n" for name in names)+"\n"


def checks():
    text = source("tests/LogicDependencies.lean")
    return text[text.index("private def dependencies"):text.index("/-- A public tactic")]


def caller(model,loop):
    if loop:
        imports,body = combine([LOAN])
        contract = "Theseus.Tests.WindowClient.Loan program (Selection.int4.template,.object)"
    else:
        imports,body = ["Theseus.Applications.SeekClient.Interface"],""
        contract = "Spec program Selection."+model["selection"]+".template"
    answer, = model["allowed"]
    return (uses(["Program",*imports])+body+"\n"+OPEN+
            f"\ntheorem caller (op : {contract}) :\n"
            f"    VerifiedMain program (· = {answer}) (fun _ => False) := by cpp_client\n"+
            reports(["caller"])+END)


def provider(model,loop):
    imports,body = combine([JOINT] if loop else SEEK)
    selection = model["selection"]
    answer, = model["allowed"]
    if loop:
        proof = """Theseus.Tests.WindowClient.Loan program (Selection.int4.template,.object) := by
  intro γ m k vs w xs
  exact Theseus.Tests.JointSearch.invoke linked"""
    else:
        proof = f"""Spec program Selection.{selection}.template :=
  Theseus.Tests.SeekSchema.contract linked .{selection}"""
    return (uses(["Caller","Theseus.Logic.Normal",*imports])+body+"\n"+OPEN+f"""
theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : {proof}

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  caller implementation

theorem safe : NormalResult program {answer} := verified.normal

"""+END)


def witness(answer):
    return (uses(["Program","Theseus.Library.Execution"])+"namespace Campaign\nopen Theseus\n"+f"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness 1000 (by decide +kernel)
"""+reports(["witness"])+END)


def binding(c,mode,loop):
    ordinal = ["int2","int4","uint2","uint4"].index(c)
    pos = (20 if mode=="raw" else 16)+ordinal
    declaration = ("Tests.JointSearch.method" if loop else f"(Tests.SeekSchema.decl .{c} .{mode})")
    target = f"Tests.SeekSchema.input .{c} .{mode}"
    core = f"""
def installedDef : Framework.Definition program := {declaration}.link linked

theorem lookup :
    program.funcs.find? (·.name == parsed.last.key) = some installedDef.fn := by
  rw [site.2]
  exact installedDef.found

theorem position : program.funcs[{pos}]? = some installedDef.fn := rfl

theorem wrongPosition : (program.funcs[{pos^1}]?).map Func.name ≠ some parsed.last.key := by
  rw [site.2]
  decide
"""
    if loop:
        return core
    return core+f"""
theorem allHoles :
    ({target}).holes.length = 7 ∧
    ∀ h ∈ ({target}).holes, Nonempty (Framework.Occurrence.At program
      ⟨``installedDef,h.path⟩ installedDef.key installedDef.signature {pos} (.expr h.term)) := by
  refine ⟨rfl, ?_⟩
  intro h mem
  have valid := (Tests.SeekSchema.success .{c} .{mode}).link linked
  exact ⟨valid.atHole ``installedDef installedDef rfl {pos} position h mem⟩
"""


def audit(m,site,loop):
    first,last = m["first"],m["last"]
    xs,k,ans = m["inputs"],m["key"],m["allowed"][0]
    c,mode,charge = m["selection"],m["mode"],m["private_slots"]
    bad_kind = c.removeprefix("u") if c.startswith("u") else "u"+c
    bad_mode = "object" if mode=="raw" else "raw"
    if loop:
        consumer = """``Tests.WindowClient.single,``Tests.WindowClient.framed,
     ``Tests.WindowClient.finishOne"""
        operational = """``Tests.JointSearch.invoke,``Tests.JointSearch.agrees,
     ``Tests.JointSearch.laws,``Framework.JointLoop.Model.Laws.rule"""
    else:
        consumer = """``Applications.SeekClient.callAt,``Applications.SeekClient.cleanup,
     ``Library.Search.Spec.framed"""
        operational = """``Tests.SeekSchema.contract,``Tests.SeekSchema.realize,``Tests.SeekSchema.recover,
     ``Tests.SeekSchema.success,``Tests.SeekSchema.expand,``Applications.Seek.selectedAt,
     ``Framework.Algorithm.Checked.link,``Applications.Seek.genericAt"""
    return (uses(["Link","Theseus.Framework.SelectionMode","Lean"])+OPEN+"open Lean\n"+f"""
def parsed := cpp_select% (Framework.Aggregate.parse program)
def query := cpp_select% (Framework.Aggregate.parse program >>= Applications.SeekClient.request)

theorem selected :
    query.input.c = .{c} ∧ query.input.mode = .{mode} ∧ query.probe = none ∧
    query.input.left = {xs[:first]} ∧ query.input.xs = {xs[first:last]} ∧
    query.input.right = {xs[last:]} ∧ query.input.key = {k} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem site : parsed.last.site = "{site}" ∧
    parsed.last.key = Selection.{c}.template.fn .{mode} := ⟨rfl,rfl⟩
{binding(c,mode,loop)}
theorem answer : query.input.answer = {ans} := rfl
theorem charged : query.input.mode.slots query.input.key query.input.xs = {charge} := rfl
theorem wrongKind : query.input.c ≠ .{bad_kind} := by
  rw [selected.1]
  intro h
  cases h
theorem wrongMode : query.input.mode ≠ .{bad_mode} := by
  rw [selected.2.1]
  intro h
  cases h
theorem stale : parsed.last.site ≠ "case.cpp:6:16" := by
  rw [site.1]
  decide
theorem wrongSlots : query.input.mode.slots query.input.key query.input.xs ≠ {charge+1} := by
  rw [charged]
  decide

"""+checks()+f"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Caller] [`Link,`Witness,`Theseus.Library.Search.Library,
    `Theseus.Applications.Seek.Implementation,`Theseus.Applications.Seek.Selected,
    `Theseus.Applications.Seek.SelectedAt,`Theseus.Library.Search.Witness]
  importBarrier [`Link] [`Witness,`Theseus.Applications.Seek.Implementation,
    `Theseus.Applications.Seek.ImplementationAt,`Theseus.Library.Search.Implementation]
  let some (.thmInfo result) := (← getEnv).checked.get.find? ``verified
    | throwError "missing linked proof"
  let .app client argument := result.value | throwError "missing single application"
  unless client.equal (mkConst ``caller) && argument.eta.equal (mkConst ``implementation) do
    throwError "different caller or provider"
  let old := [`Theseus.Applications.Seek.implementation,`Theseus.Library.Search.implementation,
    `Theseus.Applications.Seek.implementationAt,
    `Theseus.run,`Theseus.OutcomeOf,`Theseus.Library.Execution.witness]
  audit "caller" [``caller] (old ++ [``implementation,``linked,``query])
    [``program,``Framework.Aggregate.close,``Framework.Aggregate.parse,
     ``Library.Search.values.join,``Library.Search.values.split,{consumer}]
  audit "linked" [``safe] (old ++ [``query])
    [``verified,``caller,``implementation,``linked,{operational}]
"""+reports(PRINTS["Audit"][1]+([] if loop else ["allHoles"]))+END)


def final(answer):
    return (uses(["Audit","Witness","Lean"])+"namespace Campaign\nopen Lean Theseus Theseus.Logic\n"+f"""
theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨VerifiedMain.only verified, fun h => h.symm ▸ witness⟩

theorem wrongResult : ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal {answer} = .normal {answer+1} := VerifiedMain.only bad witness
  cases clash

"""+checks()+"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Witness] [`Caller,`Link,`Audit]
  audit "witness" [``witness] [``caller,``implementation,``verified,``query]
    [``program,``Library.Execution.witness]
  audit "both" [``exactResult] [] [``verified,``caller,``implementation,``witness]
"""+reports(PRINTS["Final"][1])+END)


class Profile:
    FAMILY = "search"
    FLAGS = ("--link",HEADER,"--include","examples/library","--instantiate",SELECT)
    LOCAL = (HEADER,SELECT)
    SHAPES = list(range(8))
    SHRINK = (3,255,124)
    EDGES = EDGES+EXTRA
    NODES = 10_000_000
    SAMPLE_COUNT = 128
    ORDER = ORDER
    library = staticmethod(support.library)
    # The semantic flags are read from the public library checked into the source tree.
    NATIVE = source(LIBRARY).splitlines()[3:6]
    FILES = [SELF,HEADER,SELECT,LIBRARY,JOINT,LOAN,*SEEK,"Theseus/Frontend/Header.lean",
             "Theseus/Applications/SeekClient/Interface.lean"]

    def __init__(self,mode):
        need(mode in ("loops","algorithms"),"unreviewed search profile")
        self.MODE = mode
        self.loop = mode=="loops"
        self.SEED = 122109 if self.loop else 122111
        self.REPORTS = dict(PRINTS)
        if self.loop:
            self.REPORTS["Link"] = ("Theseus.Tests.JointSearch",["agrees","stopNonempty","laws","invoke"])
        else:
            self.REPORTS["Audit"] = ("Campaign",PRINTS["Audit"][1]+["allHoles"])
        self.CHECKS = ["stale-source","changed-declaration","stale-header","stale-selector",
                       "wrongKind","wrongMode","stale","wrongSlots","wrongPosition","wrongResult"]
        tool, _ = combine([JOINT] if self.loop else SEEK)
        self.SDK = list(dict.fromkeys(SDK+tool))
        self.CONFIG = dict(mode=mode,kind="proof",family=self.FAMILY,fixedSeed=self.SEED,edges=self.EDGES,
            shapes=self.SHAPES,shrink=self.SHRINK,checks=self.CHECKS,order=self.ORDER,sdk=self.SDK,
            modules=list(self.ORDER),reports=self.REPORTS,bodyClass="assisted",
            rows=["joint" if self.loop else "algorithm"],
            mechanism=("Theseus.Framework.JointLoop.Model.Laws.rule" if self.loop else
                       "Theseus.Framework.Algorithm.Checked.link"),
            rule=("Theseus.Tests.JointSearch.invoke" if self.loop else "Theseus.Tests.SeekSchema.contract"),
            specialization=("int4.object" if self.loop else "signedness x capacity x iterator"),
            layout=("insert shape+9 blank lines before main" if self.loop else
                    "insert shape+1 blank lines before main"),sampleCount=self.SAMPLE_COUNT,
            nodes=self.NODES,flags=list(self.FLAGS),caller="Campaign.caller",
            link="Campaign.verified",safety="Campaign.safe",witness="Campaign.witness",
            observation="Campaign.exactResult")

    @staticmethod
    def domain(value):
        need(len(value)==3 and all(type(i) is int and 0<=i<n for i,n in zip(value,(8,256,125))),
             "outside public search domain")
        return tuple(value)

    def oracle(self,value):
        s,packed,q = self.domain(value)
        shape = 3 if self.loop else s
        n = 2+2*((shape//2)%2)
        xs = [(packed//(4**i))%4 for i in range(n)]
        k = q//25
        i,j = sorted([d%(n+1) for d in ((q//5)%5,q%5)])
        window = xs[i:j]
        hit = k in window
        count = window.index(k) if hit else len(window)
        mode = "raw" if shape%2==0 else "object"
        events = []
        for pos in range(i,i+count+1):
            events.extend([["ne",pos,j],["eq",pos,j]])
            if pos<j:
                events.append(["read",pos,xs[pos]])
                if pos<i+count:
                    events.append(["advance",pos])
        return dict(domain="0 <= first <= last <= capacity, live array, same owner",
                    inputs=xs,first=i,last=j,key=k,mode=mode,
                    selection=("int" if shape<4 else "uint")+str(n),
                    frame=[xs[:i],xs[j:]],events_expected=events,
                    private_slots=2 if mode=="raw" else 4+count*4+(3 if hit else 2),allowed=[i+count])

    def generate(self,value):
        lib = self.library()
        need(lib.campaign.BOUNDARIES[self.FAMILY]==EDGES,"reference boundary drift")
        s,n,q = self.domain(value)
        # Store the original triple for Rust replay. Loop shape selects the source position only.
        case = lib.campaign.Case(self.FAMILY,s,n,q)
        search = lib.campaign.Case(self.FAMILY,3 if self.loop else s,n,q).library()
        model = self.oracle(value)
        need(search.spec()==model,"search oracle disagreement")
        src = search.source()
        need(src.count("int main()")==1 and src.startswith('#include "'+HEADER+'"\n'),"unexpected case")
        offset = s + (9 if self.loop else 1)
        src = src.replace("int main()","\n"*offset+"int main()")
        key = "search::"+("cursor" if search.cursor else "pointer")+"_index"
        need(src.count(key)==1,"ambiguous call")
        row,col = next((i,r.index(key)+1) for i,r in enumerate(src.splitlines(),1) if key in r)
        need(row==6+offset and col==16,"expected source shift")
        answer, = model["allowed"]
        roles = dict(Caller=caller(model,self.loop),Link=provider(model,self.loop),
                     Witness=witness(answer),Audit=audit(model,f"case.cpp:{row}:{col}",self.loop),
                     Final=final(answer))
        need(list(roles)==list(ORDER)[1:],"missing role")
        for name,text in roles.items():
            if name not in ("Audit","Final"):
                lib.campaign.screen(text)
            printed = re.findall(r"^#print axioms (\S+)$",text,re.M)
            need(printed==self.REPORTS.get(name,("",[]))[1],"report scope "+name)
        return lib.asdict(case),src,roles


loops = Profile("loops")
algorithms = Profile("algorithms")
