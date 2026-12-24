"""Bounded checked selector comparisons on fixed public source skeletons."""

import json
import re

import b1_projection as p
from b1_projection import ROOT, same, need, intval

FW = "Theseus.Framework.Residual"
NS = "ResidualCases."
DECL = NS+"application"
CORE = "Theseus/Framework/Residual.lean"
QUEUE = "Theseus/Library/Queue/Library.lean"
HEADER = "examples/library/queue.hpp"
ERASE = "tests/framework/erase.cpp"
PROGRAMS, OPERATIONS, CONTROLS = ["tests/framework/residual/Residual"+name+".lean"
                                   for name in ("Programs","Operations","Controls")]
SKELETON, PLAN, TABLE, INPUT, PROBES, AUDIT = ["Special"+m for m in
                                              ("Skeleton","Plan","Table","Input","Reject","Audit")]
PINS = {
    "Theseus/Framework/Residual.lean": "827e701d24f9960e0511ea2169f1539c7e343957b9156f1e53c009dce232d3c2",
    "Theseus/Framework/ResidualMode.lean": "b7ba7a4dc6051c2c8ebb67c0fe1b79fb5190eae407ac38b6a601c837bc13da5e",
    "Theseus/Framework/Normalize.lean": "8137b47e5bfe7803496e518e235c10f1a18b8a5d0176114c192af69a3618b931",
    "Theseus/Machine.lean": "f0808b8eb0423b3b3dd0a260fdbfc57443de65be529203ec490137cd9fdd9e2e",
    "Theseus/Framework/Occurrence.lean": "8a1a61731faa3305b6528f62dcd01385015febb97f46a749f84aa0e243192ccf",
    "Theseus/Inputs/Queue.lean": "e86f453f8a72bae88b932ba7191f0e57cc4261ec01241f50a73ec0fd0949c0dd",
    "Theseus/Library/Queue/Library.lean": "a05e789a24e554ef5e5349c02707e894950c8834996554bb3df5f321a3f31a51",
    "examples/library/queue.hpp": "537eaab8599a1e089347ed2a05e762b8a7931bd6d4a2fb8ebdf47a58dfc140d3",
    "tests/framework/erase.cpp": "8ce3bad74426d7e41d3d7d83566b691056363e1e07646112f6b2b3d1a86bc988",
    "tests/framework/residual/ResidualPrograms.lean": "1296cb72c4641931867ada2d716843df64f554d8cf7d9264816042b19767c7de",
    "tests/framework/residual/ResidualOperations.lean": "dbfff969cb884cfb17d6e7a79ede655cebfe670fb6f840b529a1862fbd758e40",
    "tests/framework/residual/ResidualControls.lean": "d7c1c17ead5d6dbbdbce566f8292f9866d8c9b9c5ed2a1c2446c5d0e1444862a",
}


def cut(path, start, stop):
    raw = (ROOT/path).read_text()
    i = raw.index(start)
    return raw[i:raw.index(stop,i)].rstrip()+"\n"


def guards(s):
    return [0,4] if s["case"]=="queue" and s["size"]==8 else [0]


def table(s):
    return s["arm"]=="specialize"


def program(s):
    return "erase" if s["case"]=="erase" else "library"


def module(s, imports):
    ns = "InvokeCases" if s["case"]=="erase" else "Theseus.Library.Queue"
    return "".join("import "+m+"\n" for m in imports)+f"""
namespace ResidualCases
open Theseus Theseus.Framework.Residual {ns}

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

"""


END = "\nend ResidualCases\n"


def skeleton(s):
    """Preserve both old tables, extend the erase skeleton only at size eight."""
    erase = s["case"]=="erase"
    code = module(s, [FW,"EraseInput" if erase else "Theseus.Library.Queue.Library"])
    if erase:
        code += cut(PROGRAMS,"def eraseSites","def operation")
        if s["size"]==8:
            code += """
def oneIndex := erase.funcs.findIdx (·.name == "_Z9clear_oneRi")

def sites : List Site := eraseSites ++
  [⟨"_Z9clear_allPii",0,[],.block⟩,
   ⟨"_Z9clear_allPii",0,[0,1,0],.evaluating⟩,
   ⟨"_Z9clear_allPii",0,[0,1,1],.evaluating⟩,
   ⟨"_Z9clear_allPii",0,[0,2],.skip⟩,
   ⟨"_Z9clear_oneRi",oneIndex,[],.block⟩,
   ⟨"_Z9clear_oneRi",oneIndex,[0],.evaluating⟩]
"""
        else:
            code += "\ndef sites := eraseSites\n"
    else:
        code += cut(PROGRAMS,"def operation","def eraseRows")
        code += "\ndef sites := "+("(queueSites.drop 4).take 2" if s["size"]==2 else "queueSites")+"\n"
    code += f"""
theorem size : sites.length = {s["size"]} := rfl
theorem uniquePaths : (sites.map (fun q => (q.key,q.position,q.path))).Nodup := by decide +kernel

noncomputable section
open Theseus.Framework Theseus.Logic Iris Iris.BI
local bi (IProp CppGF)

"""
    return code+cut(OPERATIONS,"abbrev Procedure","variable {p")+"end\n"+END


def rule(s):
    """Only the common target and the selected, uninstantiated proof rule."""
    active = (cut(OPERATIONS,"theorem compiled","set_option") if table(s)
              else cut(OPERATIONS,"theorem direct","theorem compiled"))
    return (module(s,[SKELETON])+"open Theseus.Framework Theseus.Logic\n"+
            cut(OPERATIONS,"variable {p","theorem direct")+"\n"+active+END)


def materialize(s):
    tag = program(s)
    return module(s,[SKELETON,FW+"Mode"])+f"""def rows : List Row := cpp_residual% {tag} sites
theorem built : specialize {tag} sites = some rows := rfl
theorem length : rows.length = {s["size"]} := rfl
"""+END


def statement(s):
    name = program(s)
    return f"∃ run, Correct ``{name} {name} sites run"


def application(s):
    parents = [PLAN,"Theseus.Framework.Normalize"]+([TABLE] if table(s) else [])
    tactic = "cpp_share_terms" if s["arm"]=="normalize" else "cpp_count_terms"
    witness = ("resumeAt rows, ResidualCases.compiled built" if table(s)
               else "interpret "+program(s)+" sites, ResidualCases.direct rfl")
    return module(s,parents)+f"""theorem application : {statement(s)} := by
  {tactic} =>
    exact ⟨{witness}⟩
"""+END


def rejection(s):
    name = program(s)
    code = module(s,[INPUT]+([] if table(s) else [TABLE]))+"open Theseus.Logic\n"
    code += cut(CONTROLS,"def isTest","/-- Exact positions")
    mask = ",".join("true" if i in guards(s) else "false" for i in range(s["size"]))
    code += f"\ntheorem guards : rows.map isTest = [{mask}] := rfl\n\n"
    code += cut(CONTROLS,"noncomputable section","/-- Both Boolean")
    for i in guards(s):
        code += f"\ntheorem guard{i} : Guarded {name} sites rows {i} := guarded built rfl\n"
    code += "\nend\n\n"+cut(CONTROLS,"def dropYes","set_option maxRecDepth")
    wrong = "branch" if name=="erase" else "loop"
    code += f"""
def wrong : List Site :=
  match sites with
  | [] => []
  | q :: rest => {{q with form := .{wrong}}} :: rest

theorem wrongSkeleton : specialize {name} wrong = none := rfl

theorem sameLength : (rows.map dropYes).length = rows.length := List.length_map dropYes
"""
    for i in guards(s):
        code += f"""
theorem missing{i} (k : Code) (vs : Stack) (m : Memory) :
    interpret {name} sites {i} k vs m ≠ resumeAt (rows.map dropYes) {i} k vs m := by
  rw [sound built]
  exact fun eq => Bool.noConfusion (show true = false from congrArg firstBranch eq)

theorem badPlan{i} : ¬ Correct ``{name} {name} sites (resumeAt (rows.map dropYes)) :=
  fun eq => missing{i} [] [] {{}} (eq.1 {i} _ _ _)
"""
    return code+END


def roots(s):
    return ["size","uniquePaths","built","length","application","guards","wrongSkeleton","sameLength",
            *("guard"+str(i) for i in guards(s)),
            *(name+str(i) for i in guards(s) for name in ("missing","badPlan"))]


def reviewed(s):
    return [SKELETON,PLAN,*([TABLE,INPUT] if table(s) else [INPUT,TABLE]),PROBES]


def audit(s):
    name = program(s)
    role = procedure(s)
    spec = "``ResidualCases."
    active = ", ".join(spec+k for k in roots(s))
    inspect = "".join(f"""
  checkPass env [``guard{i}] blocked [``built, ``applyGuard]
  checkPass env [``badPlan{i}] blocked [``missing{i}, ``sound, ``built, ``dropYes]""" for i in guards(s))
    parts = ", ".join("`"+m for m in reviewed(s))
    if table(s):
        required = ["built","rows","sound","resumeAt","applyRow"]
        blocked = ["ResidualCases.direct"]
        shape = """unless run.isAppOfArity ``resumeAt 1 && run.appArg!.consumeMData.isConstOf ``rows &&
      proof.appArg!.consumeMData.isConstOf ``built do throwError "unbound residual witness" """
    else:
        required = ["selectRow"]
        blocked = ["ResidualCases.compiled","ResidualCases.rows","ResidualCases.built",
                   FW+".specialize",FW+".resumeAt"]
        shape = f"""unless run.isAppOfArity ``interpret 2 do throwError "missing interpreter"
  unless ← Meta.isDefEq run (mkApp2 (mkConst ``interpret) (mkConst ``{name}) (mkConst ``sites)) do
    throwError "expected direct interpretation" """
    denied = ", ".join("`"+k for k in blocked)
    uses = ", ".join("``"+k for k in required)
    code = module(s,[PROBES,"tests.framework.AuditParts"])+"open Lean Theseus.Tests\n"
    code += "".join("#print axioms "+NS+root+"\n" for root in roots(s))
    return code+f"""
private def expected : Prop := {statement(s)}

run_meta do
  let env ← getEnv
  let some (.thmInfo t) := env.checked.get.find? ``application | throwError "missing application"
  unless ← Meta.isDefEq t.type (mkConst ``expected) do throwError "different goal"
  let body := t.value.consumeMData
  unless body.isAppOfArity ``Exists.intro 4 do throwError "expected explicit procedure"
  let run := body.appFn!.appArg!.consumeMData
  let proof := body.appArg!.consumeMData
  unless proof.isAppOf ``ResidualCases.{role} do throwError "wrong rule"
  {shape.rstrip()}
  let some (.defnInfo decl) := env.checked.get.find? ``rows | throwError "missing residual"
  unless decl.value.consumeMData.isAppOf ``List.cons do throwError "expected literal rows"
  let blocked := [`Theseus.run, `Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat,
    `CommandCost, ``Theseus.Framework.Normalize.prepare, `ResidualCases.QueueRefusal]
  checkPass env [``rows, ``resumeAt] (blocked ++ [``{name}, ``specialize, ``selectRow,
    ``statement, ``Theseus.Framework.Revalidate.focus, ``interpret, ``Theseus.CoreLife.outgoing])
    [``Row.test, ``Row.enter, ``Row.run]
  checkPass env [``application] (blocked ++ [{denied}])
    [``{name}, ``sites, ``Correct, ``interpret, ``ResidualCases.{role}, ``transition, ``selected, {uses}]{inspect}
  let modules := [{parts}]
  checkParts env modules blocked [{active}]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing {{mod}}"
    let data := env.header.moduleData[idx]!
    logInfo m!"projection {{mod}} declarations={{data.constants.size}} directImports={{data.imports.size}}"
  logInfo "checked {s["case"]} {s["size"]} {s["arm"]} {role}"
"""+END


def procedure(s):
    return "compiled" if table(s) else "direct"


def counters(s,line):
    header, sep, raw = line.partition(" sharing="+str(s["arm"]=="normalize").lower()+" ")
    same(sep!="",True,"normalization treatment")
    same(header,"normalize some ("+DECL+")","normalization origin")

    def unique(pairs):
        need(len(dict(pairs))==len(pairs),"duplicate counter")
        return dict(pairs)

    counts = json.loads(raw,object_pairs_hook=unique)
    p.fields(counts,"visited depth binders scopes eligible distinct hits reused mismatches")
    for v in counts.values():
        intval(v)
    need(counts["visited"]>=counts["eligible"]==counts["distinct"]+counts["hits"] and
         counts["depth"]>0 and counts["scopes"]>0 and counts["binders"]<=counts["depth"],
         "normalizer observations")
    same(counts["reused"],counts["hits"] if s["arm"]=="normalize" else 0,"shared hits")
    return counts


def observation(s,operation,check):
    norm = operation.splitlines()
    same(len(norm),1,"one normalization pass")
    counts = counters(s,norm[0])
    axioms, stats, status = {}, {}, []
    for line in check.splitlines():
        if line.startswith("'"):
            found=re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            need(found,"malformed assumption report")
            name,raw=found.groups()
            values=[] if raw is None else raw.split(", ")
            need(name not in axioms and len(values)==len(set(values)) and
                 set(values)<={"propext","Classical.choice","Quot.sound"},"assumption scope")
            axioms[name]=values
        if line.startswith("projection "):
            found=re.fullmatch(r"projection (\w+) declarations=([1-9]\d*) directImports=([1-9]\d*)",line)
            need(found and found[1] not in stats,"projected declaration census")
            stats[found[1]]=dict(declarations=int(found[2]),directImports=int(found[3]))
        if line.startswith("checked "):
            status.append(line)
    same(len(check.splitlines()),len(axioms)+len(stats)+len(status),"unexpected audit output")
    same(status,[f"checked {s['case']} {s['size']} {s['arm']} {procedure(s)}"],"procedure audit")
    same(list(axioms),[NS+x for x in roots(s)],"complete root reports")
    same(list(stats),reviewed(s),"complete module census")
    return dict(assumptions=axioms,normalization=counts,modules=stats,rule=procedure(s),
                tableRole="positive" if table(s) else "control",booleanRows=guards(s))


class Specialize(p.Adapter):
    SELF = p.BASE+"b1_specialize.py"
    ROW = "specialize"
    POLICY = "80da237e4055301bee1c902129226d8fc24bbbc0d2e5787454b7d513f46a7cc6"
    MEASURED, AUDIT = INPUT, AUDIT
    SITES = ["erase","queue"]
    ARMS = ["interpret","normalize","specialize"]

    def roster(self,slots):
        same([(s["case"],s["size"],s["arm"]) for s in slots],
             [(c,m,a) for c in self.SITES for m in [2,8] for a in self.ARMS],"selector order")

    def support(self):
        for path,sha in PINS.items():
            same(p.digest(ROOT/path),sha,"selector source "+path)
        need(("-- "+HEADER+" SHA256 "+PINS[HEADER]) in (ROOT/QUEUE).read_text().splitlines(),"queue import")
        return p.support("residual-queue")

    def design(self,folder,s,deps):
        modules = {SKELETON:skeleton(s), PLAN:rule(s), TABLE:materialize(s), INPUT:application(s),
                   PROBES:rejection(s), AUDIT:audit(s)}
        texts = {name:modules[name] for name in [*reviewed(s),AUDIT]}
        case = p.graph(folder,texts,deps,AUDIT)
        active = p.links.restrict(INPUT,case["graph"],case["native"])
        same(case["order"][:len(active["order"])],active["order"],"audit control preload")
        same([m for m in active["order"] if m in texts],
             [SKELETON,PLAN]+([TABLE] if table(s) else [])+[INPUT],"active projection")
        same(FW+"Mode" in active["graph"],table(s),"residual producer visibility")
        need(not any(m.startswith("Residual") or m in ("CommandCost",FW+"Link") for m in case["graph"]),
             "legacy result in scope")
        same(case["native"],{} if s["case"]=="queue" else
             {"EraseInput":dict(definition="InvokeCases.erase",files=[ERASE],flags=[])},"imported program")
        same("Theseus.Library.Queue.Library" in case["graph"],s["case"]=="queue","second source present")
        return texts,case

    def endpoints(self,s):
        spec=[NS+"built",NS+"length",FW+".sound"]
        plan=[NS+procedure(s),NS+"size",NS+"uniquePaths"]
        operation=[DECL,NS+"guards",*(NS+"guard"+str(i) for i in guards(s))]
        return {"specialization":spec,"plan":plan,"operation":operation}

    def controls(self,s):
        return {"selection:wrong-skeleton":[NS+"wrongSkeleton"],
                "proof:missing-branch":[NS+"sameLength",
                    *(NS+x+str(i) for i in guards(s) for x in ("missing","badPlan"))]}

    def inputs(self,case,s,texts):
        return set(PINS)

    def reports(self,case,s,texts,logs):
        for m in (SKELETON, PLAN, TABLE, PROBES):
            same(logs[m], "", "unexpected output in " + m)
        result = observation(s,logs[INPUT],logs[AUDIT])
        positive = p.links.restrict(INPUT,case["graph"],case["native"])
        result["positiveFiles"] = sorted(positive["graph"])
        result["downstreamFiles"] = sorted(set(case["graph"])-set(positive["graph"]))
        return result

    def prices(self,case,s,texts,raw):
        source = [HEADER] if s["case"]=="queue" else []
        bill = p.partition(case,texts,INPUT,raw,PINS,source)
        # These groups identify charged rows inside the totals. They are not additive.
        groups = {"skeleton":[SKELETON],"residual-declarations":[TABLE],"instantiations":[INPUT]}
        bill["matrixCharges"] = {k:dict(modules=mods,tokens=sum(raw["generated"][m] for m in mods))
                                 for k,mods in groups.items()}
        bill["sharedRule"] = PLAN
        bill["positiveTable"] = table(s)
        bill["positiveOrder"] = case["order"][:case["order"].index(INPUT)+1]
        return bill


runner = Specialize()
project, sources = runner.project, runner.sources
bind, approved = runner.bind, runner.approved
produce, check = runner.produce, runner.check
