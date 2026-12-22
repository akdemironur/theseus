"""One independently compiled comparison per spatial site and matching policy.

Only the measured module supplies the selected proof. Fixed diagnostics are
separate modules and may intentionally use other policies for contrast.
"""
import json
import re

import b1_projection as b
from b1_projection import n, catalog, fields, need, same, digest, ROOT

STORE = "Theseus/Applications/Spatial.lean"
PLAN = "tests/framework/SpatialPlan.lean"
GUARD = "tests/framework/planner/Guard"
FF = "Theseus/Framework/"
NS = "Theseus.Tests.MatchStore"
BAD = "Theseus.Tests.MatchProbe"
METHOD = {"scan":"cpp_spatial", "mode-ordered":"cpp_ordered", "bounded":"cpp_reserve"}
WRITE = {"scan":"cpp_store_int", "mode-ordered":"cpp_ordered_store", "bounded":"cpp_reserve_store"}
GUARDS = {"list-gate":"GuardPop", "owner-gate":"GuardMove"}
LIBRARY = {"GuardPop":"IntList", "GuardMove":"Unique"}
UNITS = {
    "GuardPop": ("GuardPopInput", "GuardPop.program", "tests/framework/guarded_pop.cpp",
                 "examples/library/int_list.hpp", "Theseus.Applications.ChainAPI"),
    "GuardMove": ("GuardMoveInput", "Campaign.program", "tests/framework/guarded_move.cpp",
                  "examples/library/unique_int.hpp", "Theseus.Applications.Owner"),
}
SLICE = "Theseus.Logic.Indexed.slice."
RECIPES = {
    "borrow": ([SLICE+"focus", SLICE+"join", SLICE+"split"], "prefixStore"),
    "owned": (["Theseus.Library.Unique.asset.borrow"], "pointeeStore"),
    "list-gate": (["GuardPop.lendOutput", "GuardPop.lendCell"], "client"),
    "owner-gate": (["GuardMove.lend"], "client"),
}
PROBES = {
    "proof:rigid-stranded":"reserveBorrow reserveOwner retryBorrow retryOwner",
    "proof:repeated-linear":"exactRemainder linear",
    "proof:unproved-alias":"aliasProof",
    "proof:stale-generation":"stale",
    "search:cycle":"reuseAfterFailedAlternatives",
}
NEUTRAL = "Theseus.Framework.Take."
INPUT, CTRL, AUDIT = "SpatialInput", "SpatialControl", "SpatialAudit"
PINS = {
    "Theseus/Applications/Spatial.lean": "66f4a66394d55bcd46c80428e272b2abadd141f089e5948f27db2b646e28d01f",
    "tests/framework/SpatialPlan.lean": "9d255405138b2797d8ce723a7328419846318a4a2966861fa1f09624e5e8e6b2",
    "tests/framework/planner/GuardMove.lean": "de146903aa43c2a99193c9cb4a1f85a9c8974a9f22377b9600618a154fa3c342",
    "tests/framework/planner/GuardPop.lean": "082dbaae84581c258bf4c054f538a9e8bac16741835270a9d7d963c2597bc60e",
    "tests/framework/planner/GuardLink.lean": "58b0cf7497967763ae5ed5af32d27898b885f41dbeb3875e4a2a13864fbf1a18",
    "tests/framework/planner/GuardControls.lean": "57593db239858970ce0c24f9cb6ca2df822a16a980a4500beaffba5308dd47bf",
    "tests/framework/planner/GuardResults.lean": "7594f344d3511410297e8a45bd189c1e4b2b011522be33a26e9e21299dd49949",
    "tests/framework/planner/GuardWitness.lean": "426fb36b4b0ff8cd4be3ed845d8027abecba0519ae88486d374cffbbf401601f",
    "tests/framework/planner/GuardAudit.lean": "3b3b9e98ec364d0a39c6e74528528b274b3b4028a0586689416ce2743fab95fd",
    "Theseus/Framework/Spatial.lean": "58ab9424d7f0f4041004acef5a963d0ec7ca0e6ba2bf4f6dc52f8d72792e37ab",
    "Theseus/Framework/SpatialMode.lean": "babc6544cee5078439fec9dcb62fb44d8c2ab29e0ac3576dab78a135d9ae3038",
    "Theseus/Framework/SpatialPlan.lean": "6be616b08cad565ba2fb583ab4dabfed9c2c403fb02062a1e30d5f98973d67ce",
    "Theseus/Framework/ResourceLaws.lean": "ee662f1c32ec172d9c4df44633d32bae154d81bb8d31ef0469505f090f5b2252",
    "Theseus/Framework/Occurrence.lean": "8a1a61731faa3305b6528f62dcd01385015febb97f46a749f84aa0e243192ccf",
    "Theseus/Library/Unique/Asset.lean": "c71ab0b7821ce03380dc78e3ec0eb1324fa504a4a822a04ab75c70f32ad6867a",
    "Theseus/Logic/Slice.lean": "71467827ac6d72c917450051ab9c64fb08592d8a96382f0a93bb647d94e859f9",
    "tests/framework/guarded_move.cpp": "aac391a2061ef47a009866d8830dca0718679165f38784eb8b4c37742bd9247c",
    "tests/framework/guarded_pop.cpp": "8ec2854763863577f5c234fdfc3ac1840f26b5895e6b1d2fbd10f3aa4528331f",
    "examples/library/int_list.hpp": "8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca",
    "examples/library/unique_int.hpp": "80a5479fafddb0107247865809ce341c75d1fde2ca01c2974fd043de2b7c5323",
}


def checked(path):
    data = (ROOT/path).read_bytes()
    same(b.cov.digest(data), PINS[path], "spatial source "+path)
    return data.decode()


def clip(source, first, stop):
    start = source.index(first)
    return source[start:source.index(stop, start+len(first))]


def theorem(source, name):
    return clip(source, "theorem "+name, "\n\n").rstrip()+"\n"


def sig(source, name):
    return clip(source, "theorem "+name, " := by")+" := by\n"


def replace(text, a, b):
    same(text.count(a), 1, "unique cut "+a)
    return text.replace(a,b)


def prints(names):
    return "".join("#print axioms "+name+"\n" for name in names)


def store(site, arm):
    """Reprove the original signatures. Do not supply the store with a precomputed frame."""
    src = checked(STORE)
    law = "slice.focus" if site=="borrow" else "Unique.asset.borrow"
    name = RECIPES[site][1]
    take = """theorem extract (hit : xs[k]? = some x) :
    Take iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (integer γ (advance a k) g x)
      iprop((∀ z : Int, integer γ (advance a k) g z -∗ slice γ a g (xs.set k z)) ∗
            slice γ (advance a xs.length) g ys ∗ F) := by
""" if site=="borrow" else """theorem extract {s : Unique.Site} :
    Take iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (integer γ ⟨j,0⟩ 0 x)
      iprop((∀ z : Int, integer γ ⟨j,0⟩ 0 z -∗ Unique.asset γ (some (j,z))) ∗
            Unique.handle γ s (some j) ∗ F) := by
"""
    result = "import Theseus.Framework.SpatialPlan\nimport Theseus.Library.Unique.Record\n\n"
    result += "namespace "+NS+"\n"+clip(src, "open Framework", "section\n")
    result += f"section\nattribute [local cpp_resource] {law}\nset_option theseus.traceSpatial true\n\n"
    result += take+"  cpp_resources\n  "+METHOD[arm]+"\n\n"
    result += sig(src,name)+"  "+WRITE[arm]+" rhs at lhs\n\n"
    rest = ["restoreRange","lendRange"] if site=="borrow" else []
    for extra in rest:
        result += replace(theorem(src,extra), "cpp_spatial", METHOD[arm])+"\n"
    return result+"end\n\n"+prints(["extract",name,*rest])+"end "+NS+"\n"


def controls(arm):
    """Use the selected matcher on the identical leaves. Other comparisons are fixed."""
    src = checked(PLAN)
    names = [name for group in PROBES.values() for name in group.split()]
    intro = replace(src[:src.index("set_option")], "Theseus.Tests.SpatialPlan", BAD)
    pieces = []
    for name in names:
        piece = theorem(src,name)
        if name == "exactRemainder":
            piece = replace(piece,"cpp_reserve",METHOD[arm])
        if name in ("exactRemainder","reuseAfterFailedAlternatives"):
            piece = "set_option theseus.traceSpatial true in\n"+piece
        pieces.append(piece)
    tactic=METHOD[arm]
    pieces.append(f"""theorem retain :
    Take iprop(integer γ a g x ∗ integer γ b g y) (integer γ a g x) (integer γ b g y) := by
  fail_if_success
    have : Take (integer γ a g x) (integer γ a g x) (integer γ a g x) := by {tactic}
  fail_if_success
    have : Take (integer γ a g x) (integer γ b g x) iprop(emp) := by {tactic}
  fail_if_success
    have : Take (integer γ a g x) (integer γ a (g+1) x) iprop(emp) := by {tactic}
  {tactic}
""")
    return intro+"\n".join(pieces)+"\n"+prints([*names,"retain"])+"end "+BAD+"\n"


def guard(family, arm):
    """Select only one method and one caller. Keep the original route and bill."""
    native, _, _, _, provider = UNITS[family]
    src = checked(GUARD+family[5:]+".lean")
    if family=="GuardMove":
        src = replace(src,"import Program\n","import "+native+"\n")
    # Missing permission is exercised in the controls. The measured entry
    # has precisely one search at acquisition and one at restoration.
    removed = "  fail_if_success cpp_reserve"+(" [@lendCell]" if family=="GuardPop" else "")+"\n"
    src = replace(src,removed,"")
    same(src.count("cpp_reserve"),2,"guard matchers")
    src = src.replace("cpp_reserve",METHOD[arm])

    def part(partName, imports):
        full = checked(GUARD+partName+".lean")
        header = "".join("import "+m+"\n" for m in imports)+"\n"
        start = "noncomputable section" if partName=="Controls" else "open Theseus"
        common = clip(full,start,"namespace GuardMove")
        selected = clip(full,"namespace "+family,"end "+family)+"end "+family+"\n"
        if partName=="Link":
            selected = "".join(t for t in selected.splitlines(True)
                               if not t.startswith(("theorem manualLink","theorem scanLink",
                                        "theorem orderedLink","#print axioms manualLink",
                                        "#print axioms scanLink","#print axioms orderedLink")))
        return header+common+selected
    return {INPUT:src, CTRL:controls(arm), "SpatialGuard":part("Controls",[INPUT]),
            "SpatialLink":part("Link",[INPUT,provider]),
            "SpatialWitness":part("Witness",[native, "Theseus.Library.Execution",
                                                     "Theseus.Library.Unique.EventWitness"]),
            "SpatialResult":part("Results",["SpatialLink","SpatialWitness"])}


def dependencies():
    """Extend the isolated spatial registration, including deferred providers."""
    graph, native = b.support("spatial")
    same(native,{},"unrelated translation")
    for name, definition, source, header, _ in UNITS.values():
        need(name not in graph,"native collision")
        graph[name] = dict(base="@translations",path=name+".lean",imports=["Theseus.Declarations"],compile=True)
        native[name] = dict(definition=definition,files=[source,header],
                            flags=["--link",header,"--include",".","--declarations"])

    def visit(name):
        if name in graph or name.partition(".")[0] in catalog.EXTERNAL:
            return
        base, path = catalog.source(name)
        imports = catalog.imports(name,path)
        for mod in imports:
            visit(mod)
        local = name in catalog.SUPPORT or any(graph.get(m,{}).get("compile") for m in imports)
        graph[name] = dict(base=base,path=path,imports=imports,compile=local)

    for name in ("Theseus.Declarations","tests.framework.AuditParts","Theseus.Framework.Automatic.Mode",
                 "Theseus.Applications.OwnerTransfer","Theseus.Applications.ChainCallerRead",
                 "Theseus.Library.Execution","Theseus.Library.Unique.EventWitness",
                 *(u[-1] for u in UNITS.values())):
        visit(name)
    return graph,native


def boundaries(site, case, texts):
    graph, order = case["graph"],case["order"]
    closure = lambda m:n.phases.closure(graph,m)
    same([m for m in order if m in texts],list(texts),"comparison order")
    active = closure(INPUT)
    same(sorted(active.intersection(texts)),[INPUT],"open projection crossed boundaries")
    need({"Theseus.Framework.SpatialPlan","Theseus.Framework.SpatialMode"} <= active,"spatial mechanisms")
    need({"Theseus.Applications.Spatial","tests.framework.SpatialPlan","GuardAlternatives",
          "GuardMove","GuardPop","GuardResults","GuardLink","GuardWitness"}.isdisjoint(graph),"old spatial proof")
    if site not in GUARDS:
        same(case["native"],{},"store inputs")
        return
    family = GUARDS[site]
    name,definition,source,header,provider = UNITS[family]
    same(case["native"],{name:dict(definition=definition,files=[source,header],
                                   flags=["--link",header,"--include",".","--declarations"])}, "guard translation")
    need(name in active and name in closure("SpatialWitness"),"wrong guard program")
    same(graph["SpatialLink"]["imports"],[INPUT,provider],"guard provider")
    same(graph["SpatialResult"]["imports"],["SpatialLink","SpatialWitness"],"guard outcome")
    closed = {v[-1] for v in UNITS.values()} | {"Theseus.Library."+m+".Library" for m in LIBRARY.values()}
    need(not active.intersection(closed),"open consumer depends on provider")
    need(not closure("SpatialWitness").intersection((set(texts)-{"SpatialWitness"})|closed),
         "witness depends on a consumer or provider")
    name = "Theseus.Library."+LIBRARY[family]+".Library"
    need(name in closure("SpatialLink"),"absent implementation source")
    lines = (ROOT/graph[name]["path"]).read_text().splitlines()
    same([s for s in lines if s.startswith("-- ") and " SHA256 " in s
          and not s.startswith("-- Declarations ")],["-- "+header+" SHA256 "+PINS[header]],"header provenance")


def references(site):
    """Direct use counts, strongest reached guard and return-token checks."""
    if site not in GUARDS:
        return [(NS+"."+RECIPES[site][1],NEUTRAL+"restore",1)]
    fam = GUARDS[site]
    calls = ([("Theseus.Applications.Lists.empty",2),(fam+".consume",1)] if fam=="GuardPop"
             else [(fam+".observeGet",3)])
    amount = 2 if fam=="GuardPop" else 1
    calls.extend([("Theseus.Framework.Automatic.Right.short",amount),
                  ("Theseus.Framework.Automatic.Right.more",1)])
    return [(fam+".routed",n,k) for n,k in calls]+[(fam+".restore",NEUTRAL+"restore",amount)]


def challenges(site):
    result = {tag:[BAD+"."+n for n in words.split()] for tag,words in PROBES.items()}
    for control in ("proof:repeated-linear","proof:unproved-alias","proof:stale-generation"):
        result[control].append(BAD+".retain")
    if site=="owner-gate":
        result["proof:charged-skip"] = ["GuardMove.rejectCharged"]
    if site=="list-gate":
        result["proof:missing-consumption"] = ["GuardPop.consumed","GuardPop.noReturn"]
    return result


def names(items, quote="`"):
    return "["+",".join(quote+s for s in items)+"]"


def audit(site, arm, parts):
    """Use both transitive proof closure and direct occurrence counts."""
    laws, main = RECIPES[site]
    fam = GUARDS.get(site,NS)
    old = ["Theseus.Applications.Spatial","Theseus.Tests.SpatialPlan",
           "Theseus.Applications.Owning.get","Theseus.Applications.Lists.pop",
           "Theseus.Library.IntList.Client","Theseus.Library.Unique.Client","Campaign.client",
           "Campaign.verified","Campaign.witness","GateJoin"]
    expected = list(dict.fromkeys(n for v in challenges(site).values() for n in v))
    extra = ["GuardMove.rejectCopy","GuardMove.rejectThree"] if site=="owner-gate" else (
        ["GuardPop.outputOnlyOnce","GuardPop.unchanged","GuardPop.rejectSecond"] if site=="list-gate" else [])
    helpers = clip(checked(GUARD+"Audit.lean"), "private def count", "private def arms")
    source = "".join("import "+m+"\n" for m in [*parts,"tests.framework.AuditParts"])
    source += "\nnamespace SpatialAudit\nopen Lean Theseus Tests Framework"
    source += " Framework.Automatic\n" if site in GUARDS else "\n"
    source += "\n"+helpers+"set_option maxHeartbeats 12000000\n"
    source += "run_meta do\n  let env ← getEnv\n"
    for root,term,count in references(site):
        source += f"  uses ``{root} [(``{term},{count})]\n"
    indexed = fam+"."+main
    forbidden = [BAD,*old]
    required = [NEUTRAL+"rule",NEUTRAL+"restore"]
    if arm=="scan":
        forbidden.append(NEUTRAL+"regroup")
    else:
        required.append(NEUTRAL+"regroup")
    source += f"  let blocked := {names(forbidden)}\n"
    source += f"  let common := {names(required,'``')}\n"
    base = laws[:1] if site not in GUARDS else laws
    source += f"  checkPass env [``{fam}.extract] (``{indexed} :: blocked) {names(base,'``')}\n"
    if site in GUARDS:
        provider = "Owner" if site=="owner-gate" else "Nodes"
        op = ("[``Campaign.program,``Library.Unique.Spec,``GuardMove.lend,``GuardMove.observeGet,"
              "``Applications.Owning.move,``Applications.Owning.cleanup,``Automatic.Local.literalInt]" if fam=="GuardMove"
              else "[``GuardPop.program,``Library.IntList.Spec,``GuardPop.lendCell,``GuardPop.lendOutput,"
              "``GuardPop.consume,``Table.perm,``Frame.update,``Applications.Lists.discharge,"
              "``Applications.Lists.empty,``Automatic.Expression.negate]")
        source += f"""  let guarded := common ++ {op} ++ [``{fam}.routed,``{fam}.extract,``{fam}.restore,
    ``Automatic.Expression.gate,``Right.short,``Right.more,``Run.branch,``Run.inner]
  let noRun := blocked ++ [``{fam}.witness,``{fam}.disposal,``Theseus.run,``OutcomeOf,``initial_sound,
    ``Logic.adequacy,``AllocationTrace.record]
  checkPass env [``{indexed}] (`Theseus.Applications.{provider} :: ``{fam}.complete :: noRun) guarded
  checkPass env [``{fam}.complete] noRun
    (``{indexed} :: ``{fam}.header :: ``Applications.{provider}.implementation :: guarded)
  checkPass env [``{fam}.verified] noRun [``{fam}.complete,``Automatic.Complete.verified]
  checkPass env [``{fam}.witness,``{fam}.disposal]
    [``Logic.wp,``Logic.VerifiedMain,``Logic.Segment,`Theseus.Applications.{provider},``{indexed}]
    [``Library.Execution.completed,``AllocationTrace.Projection,``OutcomeOf]
  checkPass env [``{fam}.answer] blocked [``{fam}.verified,``{fam}.witness]
"""
    else:
        bridge = ["Theseus.Framework.ResourceLaw."+n for n in ("applyStore","storeChecked","Checked.close")]
        branch = ([] if arm=="scan" else bridge)
        bans = ([*bridge] if arm=="scan" else [])
        source += f"""  checkPass env [``{indexed}] ({names([fam+".extract",*bans])} ++ blocked)
    (common ++ {names(base+branch,'``')} ++ [``Take.focus,``Logic.Indexed.Expression.assign])
"""
        for claim,law in zip(["restoreRange","lendRange"],laws[1:]):
            source += f"  checkPass env [``{fam}.{claim}] blocked [``{law}]\n"
    source += f"""  checkPass env [``{BAD}.retain] [``Take.repeatable] [``Take.first]
  checkParts env {names(parts)} {names(old)}
    {names([indexed,*expected,*extra],'``')}
  logInfo "checked spatial {site} {arm}"
end SpatialAudit
"""
    return source


def occurrence(name, path=""):
    return "v1/"+"".join("s"+str(len(t.encode()))+":"+t for t in name.split("."))+"/"+path


def recipe(root, obj):
    """Read the structural trace, separating actual leaves from demand permutations."""
    need(type(obj) is dict, "recipe node")
    keys = set(obj)
    if keys=={"origin","path"}:
        path, origin = obj["path"],obj["origin"]
        need(type(path) is list and all(type(i) is int and i in (0,1) for i in path),"source path")
        stem = root+("." if not root.endswith("/") else "")
        need(type(origin) is str and origin.startswith(stem) and
             re.fullmatch(r"[0-5](?:\.[0-5])*",origin[len(stem):]),"occurrence")
        return [(origin,path)],[],0
    if keys=={"picked","permutation"}:
        picked = recipe(root,obj["picked"])
        order,laws,closed = recipe(root,obj["permutation"])
        need(len(order)==len({k for k,_ in order}) and len(order)>=2 and not laws and not closed,"regrouping")
        return picked
    if keys=={"both"}:
        need(type(obj["both"]) is list and len(obj["both"])==2,"pair")
        a,c = obj["both"]
    elif keys=={"extract","input","constants"}:
        need(obj["extract"] in [NEUTRAL+n for n in ("after","only","focus")],"law application")
        leaves,laws,closed = recipe(root,obj["input"])
        constants = obj["constants"]
        need(type(constants) is list and all(type(n) is str and n for n in constants),"law constants")
        return leaves,laws+constants,closed
    elif keys=={"consume","restore"}:
        a,c = obj["consume"],obj["restore"]
    else:
        raise ValueError("unexpected recipe constructor")
    left,ll,lc = recipe(root,a)
    right,rl,rc = recipe(root,c)
    return left+right,ll+rl,lc+rc+int("consume" in obj)


def stock(root, origins, paths):
    """Preserve each physical input occurrence, even at equal assertions."""
    stem = root+("" if root.endswith("/") else ".")
    same(sorted(origins),sorted(stem+p for p in paths.split()),"discharged occurrences")


def leaf(record, root, arm, laws=(), close=0, prior=0):
    fields(record,"version backtrack root tried total limit skipped recipe remaining")
    same([record[k] for k in ("version","backtrack","limit","root")],
         [1,arm=="bounded",256,root],"planner origin")
    tried = b.intval(record["tried"],1)
    same(record["total"],prior+tried,"attempt conservation")
    need(record["total"]<=256 and isinstance(record["remaining"],str) and record["remaining"],"planner limits")
    skips = record["skipped"]
    need(type(skips) is list and len(skips)<=256 and all(type(t) is str and t for t in skips),"rejected choices")
    picked,constants,restorations = recipe(root,record["recipe"])
    origins = [k for k,_ in picked]
    need(len(origins)==len(set(origins)) and len(origins)<=tried,"linear leaf")
    # No contraction before the first pick. An origin and a current path
    # are distinct fields, even when the first unique atom is a deep leaf.
    stem = root+("" if root.endswith("/") else ".")+"0."
    need(origins[0].startswith(stem),"first source must be physical")
    same(picked[0][1],[int(p) for p in origins[0][len(stem):].split(".")],"first source path")
    if root==occurrence(BAD+".exactRemainder"):
        same([path for _,path in picked],[[1,0],[1]],"second path after contraction")
    same(restorations,close,"return tokens")
    known = {n for group,_ in RECIPES.values() for n in group}
    same(sorted(n for n in constants if n in known),sorted(laws),"forward laws")
    return origins


def parse(log, names):
    traces, reports = [], []
    for line in log.splitlines():
        if line.startswith(("{","[")):
            obj = json.loads(line)
            same(line,json.dumps(obj,ensure_ascii=False,separators=(",",":"),sort_keys=True),"canonical planner log")
            traces.append(obj)
        else:
            hit = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            need(hit is not None,"unexpected theorem report")
            axs = hit[2].split(", ") if hit[2] else []
            need(set(axs)<={"propext","Quot.sound","Classical.choice"} and len(axs)==len(set(axs)),"assumptions")
            reports.append((hit[1],axs))
    same([r for r,_ in reports],names,"named theorem reports")
    return traces,reports


def mode(site, table):
    need(type(table) is list and len(table)==1,"registered rule inventory")
    row, = table
    fields(row,"theorem type direction cost rigid recover conditions")
    same([row[f] for f in ["theorem","direction","cost"]],[RECIPES[site][0][0],"forward",1],"registered law")
    need(type(row["type"]) is str and row["type"],"missing resource type")
    grouped = [row[f] for f in ("rigid","recover","conditions")]
    need(all(type(g) is list for g in grouped),"mode lists")
    all_args = [b.intval(i) for g in grouped for i in g]
    size = 7 if site=="borrow" else 3
    same(sorted(all_args),list(range(size)),"coverage of rule arguments")
    same(grouped[2],[size-1] if site=="borrow" else [],"rule side condition")
    same(grouped[0],[],"unexpected rigid parameter")
    same(grouped[1],sorted(grouped[1]),"parameter order")


def traces(site, arm, values):
    """Trace output can be delivered asynchronously between declarations."""
    laws,name = RECIPES[site]
    fam = GUARDS.get(site,NS)
    tables = [t for t in values if isinstance(t,list)]
    same(len(tables),int(site not in GUARDS),"mode reports")
    if tables:
        mode(site,tables[0])
    want = {}
    if arm!="scan":
        if site in GUARDS:
            move = fam=="GuardMove"
            want[occurrence(fam+".extract")] = (laws,0,"0.0" if move else "0.0 0.1")
            want[occurrence(fam+".restore")] = ([],1 if move else 2,
                "0.0 0.1.0 0.1.1" if move else "0.0.0 0.0.1 0.1.0 0.1.1")
        else:
            want[occurrence(NS+".extract")] = (laws[:1],0,"0.1.1")
            if site=="borrow":
                want[occurrence(NS+".restoreRange")] = ([laws[1]],0,"0.0 0.1.0 0.1.1")
                # split produces a new sibling at the selected demand's child 5.
                want[occurrence(NS+".lendRange")] = ([laws[2]],0,"0.0 0.1 1.0.5")
    total, stores = 0,0
    for row in values:
        if isinstance(row,list):
            continue
        if "root" in row:
            need(row["root"] in want,"unknown or duplicate search")
            matched,closed,paths = want.pop(row["root"])
            origins = leaf(row,row["root"],arm,matched,closed)
            stock(row["root"],origins,paths)
            total += row["tried"]
        else:
            fields(row,"version extract restore")
            same([site in GUARDS,arm=="scan",stores,row["version"]],[False,False,0,1],"whole store")
            load,put = row["extract"],row["restore"]
            held = leaf(load,occurrence(NS+"."+name,"0"),arm,laws[:1])
            stock(load["root"],held,"0.1.1")
            closed = leaf(put,occurrence(NS+"."+name,"1"),arm,close=1,prior=load["total"])
            stock(put["root"],closed,"0.0.0 0.0.1 0.1.0 0.1.1.0 0.1.1.1")
            total += put["total"]
            stores += 1
    same([want,stores],[{},int(site not in GUARDS and arm!="scan")],"complete planner coverage")
    return total if arm!="scan" else None


def probes(arm, values):
    want = {occurrence(BAD+".reuseAfterFailedAlternatives"):"bounded"}
    repeated = occurrence(BAD+".exactRemainder")
    if arm!="scan":
        want[repeated]=arm
    for row in values:
        root = row["root"]
        need(root in want,"unexpected comparison probe")
        origins = leaf(row,root,want.pop(root))
        if root==repeated:
            same(origins,[root+"0.1.0",root+"0.1.1"],"two equal but distinct leaves")
        else:
            stock(root,origins,"0.0 0.1")
            need(any(t.startswith("cycle ") for t in row["skipped"]),"no observed cycle")
    need(not want,"missing comparison probe")


def archives(site):
    origin = {PLAN,GUARD+"Audit.lean"}
    if site not in GUARDS:
        return origin|{STORE}
    return origin|{GUARD+t+".lean" for t in (GUARDS[site][5:],"Controls","Link","Witness","Results")}


def planner_costs():
    """Disjoint views of the planner's implementation. Never add them to whole-file prices."""
    path = FF+"SpatialPlan.lean"
    lines = checked(path).splitlines(True)
    first,rows = 1,[]
    for last,kind in [(33,"store-bridge"),(157,"recipes"),(194,"index"),(216,"law-directions"),
                      (257,"output-modes"),(295,"fuel"),(331,"index"),(361,"output-modes"),
                      (466,"recipes"),(508,"fuel"),(592,"recipes")]:
        rows.append([first,last,kind,n.lex("".join(lines[first-1:last]),".lean")])
        first=last+1
    same(len(lines),first-1,"planner extent")
    return path,rows


class Spatial(b.Adapter):
    ROW = "match"
    POLICY = "bf90cb4c8119a0adc498efccf82d2f3cf41326e07f3e0cfeeae43f0d12f8c661"
    SITES, ARMS = list(RECIPES), list(METHOD)
    MEASURED, AUDIT, SELF = INPUT, AUDIT, b.BASE+"b1_match.py"

    def endpoints(self, slot):
        site = slot["case"]
        laws, name = RECIPES[site]
        fam = GUARDS.get(site,NS)
        return dict(law=laws,take=[fam+".extract"],indexed=[fam+"."+name])

    def controls(self, slot):
        return challenges(slot["case"])

    def support(self):
        return dependencies()

    def design(self, folder, slot, deps):
        site, arm = slot["case"],slot["arm"]
        if site in GUARDS:
            texts = guard(GUARDS[site],arm)
        else:
            texts = {INPUT:store(site,arm),CTRL:controls(arm)}
        texts[AUDIT] = audit(site,arm,list(texts))
        case = b.graph(folder,texts,deps,AUDIT)
        boundaries(site,case,texts)
        first = b.links.restrict(INPUT,case["graph"],case["native"])["order"]
        same(case["order"][:len(first)],first,"open proof order")
        return texts,case

    def inputs(self, case, slot, texts):
        site = slot["case"]
        files = archives(site)
        files |= {row["path"] for row in case["graph"].values() if row["path"] in PINS}
        if site in GUARDS:
            files.update(UNITS[GUARDS[site]][2:4])
        for p in files:
            same(digest(ROOT/p),PINS[p],"spatial prerequisite "+p)
        return files

    def reports(self, case, slot, texts, logs):
        site,arm = slot["case"],slot["arm"]
        fam = GUARDS.get(site,NS)
        reports,data = {},{}
        for mod,src in texts.items():
            if mod==AUDIT:
                continue
            prefix = BAD if mod==CTRL else fam
            names = [prefix+"."+n for n in re.findall(r"^#print axioms (\S+)$",src,re.M)]
            need(names,"unreported comparison")
            data[mod],reports[mod]=parse(logs[mod],names)
            if mod not in (INPUT,CTRL):
                same(data[mod],[],"out-of-scope matching diagnostics")
        trials = traces(site,arm,data[INPUT])
        probes(arm,data[CTRL])
        expect = [f"{root} uses {n} {k} times" for root,n,k in references(site)]
        checks = logs[AUDIT].splitlines()
        same(checks[:len(expect)],expect,"term occurrences")
        same(checks[-1],"checked spatial "+site+" "+arm,"dependency audit")
        for line in checks[len(expect):-1]:
            hit = re.fullmatch(r"proof occurrence (.+) in (\S+) also resolves in (\S+)",line)
            need(hit and hit[2] in set(texts)-{AUDIT} and hit[2]!=hit[3],"unexpected audit message")
        return dict(reports=reports,checks=checks,attempts=trials,
                    application=data[INPUT],controls=data[CTRL])

    def prices(self, case, slot, texts, raw):
        bill = b.partition(case,texts,INPUT,raw,references=archives(slot["case"]))
        path,groups = planner_costs()
        same(sum(row[-1] for row in groups),raw["wholeFiles"][path],"planner subpartition")
        bill["withinWholeFiles"]={path:groups}
        return bill


assign = Spatial()
project, sources, produce, check = assign.project, assign.sources, assign.produce, assign.check
