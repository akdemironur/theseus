"""Six ordered interactive pruning slots. The supervisor supplies each child."""
from collections import Counter
from dataclasses import asdict
from difflib import unified_diff
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import os
import re
import sys
import time

import b1_projection as b
from b1_projection import ROOT, BASE, n, cov, need, same, fields, key, digest, intval, replay

SELF=BASE+"b1_prune.py"
PR="tests/framework/pruning/"
POLICY="b98ed3f6127ece6a1dd34112c722dda7776fcced5366515046582dd6b496f81a"
LIMITS=dict(n.CAP, seconds=45, fresh=False)
SITES=["scan","unique"]
ARMS=["original","one-removed","retained-union"]
CONTROLS=["proof:required-annotation","audit:changed-observable","audit:hidden-registration"]
PINS={
    PR+"prune.py":"506892b7922de5ba0fc48ac61190842b740daa28df75a2b4d8e663b99dd6ac0b",
    PR+"account.py":"f93a555ffe9e9ad415cef58ca79c804fa34272333ea0e7001875e91743005b56",
    "Theseus/Applications/OwnerClientA.lean":"239ccc25ea1ea93a074817cf148d4aab5acd460eac0e4833d4136244af225180",
    "Theseus/Applications/OwnerClientB.lean":"6f137c32d4d133e491b19ecce74b8b732807fd308447ff48d59fd9321ac8b363",
    "Theseus/Applications/OwnerClientC.lean":"de1e62224ecff2eb1be6a0e026d9fd782a9dfd9458b0f46f922c32a00b3863ee",
    "Theseus/Applications/OwnerClientCompat.lean":"7a163aa060486ab316af44b85dda26dc208cb254a455e676b32b618971fac9fe",
    "Theseus/Applications/OwnerClientLink.lean":"1e49720a5cfb450b584a74469bbbf19e3a7434ab31c87e8eefe22eb268b8094f",
    "Theseus/Applications/OwnerExact.lean":"ebe993ddc999908135e3ac3bd55f9dbe0d348c13abab2d052e67b0209d46c5b7",
    "Theseus/Applications/OwnerLaunch.lean":"35851b9e5560a81bcaf7f17e4c90890f9d2f4681e62e335561347b41a12e0918",
    "Theseus/Applications/OwnerLaunchA.lean":"fb45191799a6fc5c0c4153d74364b2b06ad869fab8bb5f27e3634b4637d8e9c2",
    "Theseus/Applications/OwnerLaunchB.lean":"2b0455f570f69222067f7dd16977fb897909803785a8487a725fcc2a79d6b061",
    "Theseus/Applications/OwnerRegistration.lean":"4f597c6bbdf7c31fb1fa2e5f3a4826a4affb2eaa86f5d0f58b747fddf89ecdea",
    "Theseus/Applications/OwnerTransfer.lean":"7debc349666da69b3db9763ed325db04a9e6f8a1c495e041586209a6ecf60b95",
    "Theseus/Applications/OwnerWitness.lean":"137535afd30d19ae19869222b8053e82650df0b71659cf1b84f8a7500a8b4010",
    "Theseus/Applications/Seek/Body.lean":"4bf3063259700dd6e7d4e6d7c30446bd257e90efa5103295d3a8b081c4592ac5",
    "Theseus/Applications/Seek/CursorOps.lean":"3d56af3e77dbacdca77dce74c044ff16bf6f5c11ad8329b9eddb6b6d626f6d34",
    "Theseus/Applications/Seek/Implementation.lean":"534045d5ea52491336425fe57423f04ff50e1873eff950243b729cbc559e034f",
    "Theseus/Applications/Seek/ImplementationAt.lean":"b46791816801e39e8ceccc201e56112b1499920f156709eb836a574552243aeb",
    "Theseus/Applications/Seek/PointerOps.lean":"82239372e52f4615c70265d91e57af864f3a388bf2760111c61afd12ada352c0",
    "Theseus/Applications/Seek/Traversal.lean":"9f466255cd5fb0da293dc5804f41a37b87fd350ff4bda96896934265f5444257",
    "Theseus/Applications/SeekClient/Public.lean":"0b6f4c22c8f7c99946ae3d9dee97e7c8c10436b60dee8aa77ccb05ad911cf393",
    "Theseus/Applications/SeekGuarded.lean":"6af8706456b1ca2865801cd5d11982e6f8485a828c03876bbd92f5b719c54177",
    "Theseus/Applications/SeekLink.lean":"8b77700960b960823bd8556dc5abf292e0447710f8fb4dbe9dd485abf007b82a",
    "Theseus/Applications/SeekOriginalLink.lean":"718fc17ddaa907163e1f62790da43c69d331480f4f799c3a235489c1f76c0f96",
    "Theseus/Applications/SeekResults.lean":"106814dbb2a6d24e057342da14bc5b78dc5b1064f198baf5bfe28666497810fb",
    "Theseus/Applications/SeekWitness.lean":"62eafc0429b5ff8b7edafe1ab7d15b71263261593a3283b4ad4490c74aee0699",
    "Theseus/Inputs/Search.lean":"12575413c26b992e09e0f070f5aa7f269c9d1da277e77071c48fb9c989d6bf63",
    "Theseus/Library/Search/Cursor.lean":"18aae7a639a9f0a3cd49148e243224971ff01b48e820be6e24781c2d4130cc75",
    "Theseus/Library/Search/Library.lean":"747a3b39dcbaadd634f4fce8bbd4ab0fd8153d402d808f7478fb4371373745c1",
    "Theseus/Library/Search/Pointer.lean":"530325508e4b018483c4c30891dfe45fcaf2deb78350bf85a102da3fe4d5f07f",
    "Theseus/Library/Unique/Interleaved.lean":"99e0fa2ed59b080450f1211700f9a40282756d88db6f5137ced04887740e32f8",
    "Theseus/Library/Unique/Library.lean":"36d9a314e7adeea8864cba5d1720e43eac218809c885136bfa54eb6c3edd10a1",
    "Theseus/Library/Unique/ProgramA.lean":"6e892a613451b30620f0dee8df1e19b4158fbf7c2d6ebfae6d7b39b8c7044e4d",
    "Theseus/Library/Unique/ProgramB.lean":"f8c4d7a040f2474c0a2d3ee44b10d1c7c15680c6287eaaa5362dea64cda3cae7",
    "Theseus/Library/Unique/Witness.lean":"ae3ea2e3b4ec60c934b32dbacd1d3d04dce2195ab13423b59e77e93fc194ef44",
    "examples/library/search.hpp":"fc0122b94574085537441ad12405606770140cd5bd938b85aa6c75b2f37f1116",
    "examples/library/search_cursor.cpp":"5ba8ea482019e27fbadfdf9d9a7b480d93cd952f9e3f41797aa445363816f7f0",
    "examples/library/search_pointer.cpp":"787bb5e598e8c24b9599e2a99a2251bd53691b69b048f67e6b6c16848d2acfbc",
    "examples/library/search_selection.cpp":"179ae30ac576ab9265e087d78daf449d621f78ad3dc6acbe946b3706aa8e3c38",
    "examples/library/unique_a.cpp":"f98d84fb32db0921a3c56baeb2678251109f3209eab6066a3930a07b4ad3cfc2",
    "examples/library/unique_b.cpp":"4f1213e7315092b9a9be476255057bff7d75b258d16efbd689a9ff1c25e19a38",
    "examples/library/unique_int.hpp":"80a5479fafddb0107247865809ce341c75d1fde2ca01c2974fd043de2b7c5323",
    "examples/library/unique_interleaved.cpp":"8c962bc3271b877f132e5868a4696d6a51add53a23760ac32f8a06bfd867b50f",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/OwnerLaunchControls.lean":"7995a0b7dab633af129fb8339b07950d1b3bcdbc35185b9fe931382d0e8807d6",
    "tests/framework/Ownership.lean":"2a0a9c583a77476f05fab416a69aec97265e600be84cbb7e9ac69a70bb603512",
    "tests/framework/SearchBody.lean":"261b25ade979252287549f565d5abfa2575538838c62e555a4c0a95fc9709f55",
    "tests/framework/SearchClient.lean":"418b0cd184cb33eb916c0b759048c170ff15de2cf4d6da1adbb151b796d0eccd",
    "tests/framework/SearchInterface.lean":"78717a18ecb8a3bd9185c2e9d29fad574b38a6ea5710464de65582bfe955c59d",
    "tests/framework/WhileSearch.lean":"9ddd4658646b2178d31c3056a468d26b22e17b177433dd593f3c7efbfb94f622",
    "tests/framework/pruning/PruneAudit.lean":"f5d59c7d6d352512a26513f0ea9fd370fbfad2d94d5c7343e172810b00ec1882",
    "tests/framework/pruning/ScanAudit.lean":"47c6b25e6b8c064e622df2e852c5ecd41829b9b81bddefd0dfc8b21b8d5b5336",
    "tests/framework/pruning/UniqueAudit.lean":"794a2fb90153c9334231e0777b3119d148a7aa9c5a4b10a35249e592fb8c6dda",
    "tests/framework/search_guarded.cpp":"8fa5f8e4de1035684fc795d1ef7cba057eb1a9502ecc757ecb1687de24c75263",
}


def source(path):
    need(Path(path).is_relative_to(".") and (ROOT/path).resolve()==ROOT/path,"indirect source")
    raw=(ROOT/path).read_bytes()
    if path in PINS:
        same(cov.digest(raw),PINS[path],"reviewed source "+path)
    return raw.decode("utf8")


def tools():
    # Import the two public, fixed byte strings only. Neither CLI is invoked.
    def load(name, file):
        spec=spec_from_file_location(name,ROOT/file)
        mod=module_from_spec(spec)
        sys.modules[name]=mod
        exec(compile(source(file),str(ROOT/file),"exec"),mod.__dict__)
        return mod
    old_path=sys.path.copy()
    labels=["prune","_b1_prune_prices"]
    old={k:sys.modules[k] for k in labels if k in sys.modules}
    try:
        p=load(labels[0],PR+"prune.py")
        a=load(labels[1],PR+"account.py")
        need(p.ROOT==ROOT and p.TIMEOUT==45 and a.p is p and
             p.strip_comments is n.meter.strip_comments and p.WORD is n.meter.WORD,"wrong pruning host")
        return p,a
    finally:
        for k in labels:
            sys.modules.pop(k,None)
        sys.modules.update(old)
        sys.path[:]=old_path


p,meter=tools()


def names(ns, ids):
    return [ns+"."+n for n in ids.split()]


APP="Theseus.Applications"
OW=APP+".Owning"
SC=APP+".SeekClient"
LU="Theseus.Library.Unique"
ENDPOINTS={
    "scan":dict(operation=["WhileSearch.scan",APP+".Seek.Operations.traverse",
                            APP+".Seek.implementationAt",APP+".Seek.implementation"],
                client=names(SC,"pointerCaller cursorCaller guardedCaller"),
                link=names(SC,"verifiedPointer verifiedCursor verifiedGuarded comparePointer compareCursor"),
                adequacy=names(SC,"safePointer safeCursor safeGuarded exactPointer exactCursor exactGuarded"),
                witness=names(SC,"witnessPointer witnessCursor witnessGuarded")),
    "unique":dict(operation=names(OW,"handed move take provider"),
                client=names(OW,"callerA callerB first second alternate"),
                link=names(OW,"Launch.verifiedA Launch.verifiedB originalA originalB completeA completeB completeC"),
                adequacy=names(OW,"verifiedA verifiedB verifiedC exactA exactB exactC"),
                witness=names(LU,"witnessA witnessB historyA historyB")+[OW+".reachable"])}
REGISTRY={"cpp_ledger":[OW+".provider"],
          "cpp_operation":names(OW,"empty fresh move take get read self assign resetNew resetNull")}
HIDDEN={"unique":"registration drift in cpp_operation",
        "scan":"registration drift in Aggregate.Interface"}
SELECTED="selected "+SC+".interface"
SCAN_INTERFACE="""
open Lean.Meta in
run_meta do
  let ty ← mkAppM ``Theseus.Framework.Aggregate.Interface #[mkConst ``Theseus.Library.Search.Spec]
  let inst ← synthInstance ty
  unless inst.consumeMData.isConstOf ``Theseus.Applications.SeekClient.interface do
    throwError "registration drift in Aggregate.Interface"
  logInfo "selected Theseus.Applications.SeekClient.interface"
"""


def row_slots(matrix):
    row,=[r for r in matrix["rows"] if r["id"]=="prune"]
    same(key(row),POLICY,"prune row")
    slots={}
    for s in cov.slots(dict(matrix,rows=[row]),[]):
        same([s[f] for f in ("lane","input","cohort","protocol","condition","output","trial")],
             ["serial","interactive","public","ordered",None,"first",1],"ordered only")
        same(s["controls"],CONTROLS,"pruning controls")
        same(s["replay"],list(ENDPOINTS[s["case"]]),"pruning roles")
        slots["slot/"+s["slot"]]=s
    same([(s["case"],s["arm"]) for s in slots.values()],[(c,a) for c in SITES for a in ARMS],"order")
    return slots


def batches(site,arm):
    package=p.PACKAGES[site]
    entries=[e for e in p.ENTRIES if e.module in package]
    need(any(e.failure for e in entries) and any(not e.failure for e in entries),"contrast")
    if arm=="original":
        return [(arm,[])]
    if arm=="one-removed":
        return [(e.label,[e]) for e in entries]
    same(arm,"retained-union","unreviewed pruning arm")
    return [(arm,[e for e in entries if not e.failure])]


def filename(mod):
    return mod.replace(".","/")+".lean"


def trials(site):
    """All real imports of the trial packages. Do not flatten external consumers."""
    package=p.PACKAGES[site]
    graph={}
    def visit(mod):
        if mod in graph or mod.partition(".")[0] in b.catalog.EXTERNAL:
            return
        need(mod not in package.values(),"unrebound consumer of "+mod)
        need(mod.startswith("Theseus."),"unreviewed support "+mod)
        path=filename(mod)
        raw=source(path)
        imports=b.catalog.imports(mod,path)
        same(len(imports),len(re.findall(r"^(?:public )?import\b",raw,re.M)),"nonliteral support")
        graph[mod]=dict(path=path,base=".",imports=imports,compile=False)
        for child in imports:
            visit(child)
    for mod in package.values():
        path=filename(mod)
        raw=source(path)
        deps=b.catalog.imports(mod,path)
        same(len(deps),len(re.findall(r"^(?:public )?import\b",raw,re.M)),"nonliteral input")
        for child in deps:
            if child not in package.values():
                visit(child)
    mask="Theseus.Library."+("Search." if site=="scan" else "Unique.")
    native={}
    for src,mod,name,args in p.sources():
        if not (mod.startswith(mask) or site=="scan" and mod==APP+".SeekGuarded"):
            continue
        need(mod in graph,"input outside closure "+mod)
        file=filename(mod)
        raw=source(file)
        labels=[src]+([args[1]] if args[0]=="--link" else [])
        if "--instantiate" in args:
            labels.append(args[args.index("--instantiate")+1])
        pairs=re.findall(r"^-- (\S+) SHA256 ([a-f0-9]{64})$",raw,re.M)
        same([x for x in pairs if x[0]!="Declarations"],[(f,digest(ROOT/f)) for f in labels],"input order")
        same(raw.count("def "+name+" : Theseus.Program :="),1,"imported definition")
        native[mod]=dict(files=labels,flags=args,source=file,definition=name)
    same(len(native),4,"header and three programs")
    return dict(graph=graph,order=[],native=native,root="Prune")


def sources(slots):
    same(slots,list(row_slots(cov.policies()[1]).values()),"public pruning roster")
    paths={SELF,b.SELF,b.n.SELF,b.j.SELF,BASE+"b1_links.py",BASE+"b1_coverage.py",
           BASE+"b1_order.py",BASE+"matrix/plan.json",*b.catalog.TOOLS,
           "scripts/framework_measure.py","tests/framework/KernelDeps.lean",*PINS,
           "lean-toolchain","lakefile.toml","lake-manifest.json"}
    for site in SITES:
        case=trials(site)
        paths.update(filename(x) for x in p.PACKAGES[site].values())
        paths.update(x["path"] for x in case["graph"].values())
        for spec in case["native"].values():
            paths.update(spec["files"])
    for path in PINS:
        source(path)
    return sorted(paths)


def diffs(original,edited,edits):
    result={}
    for tag,left,right in [("remove",original,edited),("restore",edited,original)]:
        pieces=[]
        for mod,body in left.items():
            file=mod+".lean"
            pieces.extend(unified_diff(body.splitlines(True),right[mod].splitlines(True),file,file))
        result[tag+".diff"]="".join(pieces)
    for mod,text in edited.items():
        lines=original[mod].splitlines(True)
        for e in sorted((e for e in edits if e.module==mod),key=lambda e:e.line):
            at=sum(map(len,lines[:e.line-1]))+lines[e.line-1].index(e.remove)
            text=text[:at]+e.remove+text[at:]
        same(text,original[mod],"reverse byte edit")
    return result


def observable(site,edited,edits):
    mod,old,new=(("TrialScan","tests w.key xs) (fun","0) (fun") if site=="scan" else
                 ("TrialOwnerLaunch","(· = 42)","(· = 43)"))
    same(edited[mod].count(old),1,"observable cut")
    altered=dict(edited,**{mod:edited[mod].replace(old,new)})
    try:
        p.integrity(p.PACKAGES[site],edits,altered)
    except ValueError as error:
        same(str(error),"changed observable or input in "+mod,"observable rejection")
        return dict(module=mod,old=old,new=new,message=str(error))
    raise ValueError("observable mutation accepted")


def audits(site,edited):
    audit=site.title()+"Audit"
    text=source(PR+audit+".lean")
    proof={"KernelDeps":source("tests/framework/KernelDeps.lean"),"PruneAudit":source(PR+"PruneAudit.lean")}
    if site=="scan":
        text+=SCAN_INTERFACE
        direct=edited["TrialScan"]
        rank=direct.replace("rank a := a.2.length","rank _ := 0").replace(
            "exact Nat.lt_succ_self _","change (0:Nat) < 0")
        need("rank _ := 0" in rank and "change (0:Nat) < 0" in rank,"rank control")
        # Also handle a trial which removed one of the explicit shape arguments.
        body="""    cases step with
    | skip _ _ _ _ miss =>
      simp only [search,Method.padded_size,ops.size,tests,miss,↓reduceIte]
      omega"""
        same(direct.count(body),1,"cost control")
        charge=direct.replace(body,"    cases step\n    simp only [search,Method.padded_size,ops.size,tests]")
        extra={"StuckRank":rank,"MissingCharge":charge}
        failures={"StuckRank":"0 < 0","MissingCharge":"case vc.«while.cost».cost"}
        rogue="""import TrialCaller
open Theseus
instance (priority := high) indirectCase :
    Framework.Aggregate.Interface Library.Search.Spec := Applications.SeekClient.interface
"""
    else:
        # Removing a registration from an otherwise intact list must fail even
        # if no expression is elaborated under that modified provider.
        reg=edited["TrialRegistration"]
        same(reg.count(" empty fresh move take "),1,"provider registration")
        order=text[text.index("  PruneAudit.order `cpp_ledger"):text.index("  let env ←")]
        extra={"MissingMove":reg.replace(" empty fresh move take "," empty fresh take "),
               "MissingOrder":"""import PruneAudit
import MissingMove
open Lean Theseus Theseus.Applications Owning
run_cmd Lean.Elab.Command.liftCoreM do
"""+order}
        failures={"MissingOrder":HIDDEN[site]}
        rogue="""import TrialRegistration
@[cpp_operation] def indirectMove := @Theseus.Applications.Owning.move
"""
    proof[audit]=text
    proof.update(extra)
    proof.update(Rogue=rogue,Layer="import Rogue\n",Smuggled="import Layer\n"+text)
    failures["Smuggled"]=HIDDEN[site]
    return proof,failures


def design(site,label,edits):
    pkg=p.PACKAGES[site]
    original=p.materialize(pkg,[])
    edited=p.materialize(pkg,edits)
    p.integrity(pkg,edits,edited)
    extras=diffs(original,edited,edits)
    changed=observable(site,edited,edits)
    stop=next((e for e in edits if e.failure),None)
    if stop:
        need(edits==[stop],"expected singleton rejection")
        at=list(pkg).index(stop.module)+1
        attempts={k:edited[k] for k in list(pkg)[:at]}
        failures={stop.module:stop.failure}
        blocked=list(pkg)[at:]
        checked=[]
    else:
        extra,failures=audits(site,edited)
        attempts={**edited,**extra}
        blocked=[]
        checked=[m for m in attempts if m not in failures]
    done=set()
    for mod,raw in attempts.items():
        for child in re.findall(r"^import (\S+)$",raw,re.M):
            need(child not in attempts or child in done,"creation order "+mod+" needs "+child)
            need(child not in blocked and child not in pkg.values(),"escaped projection")
        if mod not in failures:
            done.add(mod)
    budget=dict(label=label,edits=list(map(asdict,edits)),blocked=blocked,stages=list(attempts),
                limits=LIMITS,attempts=1,workers=1,expected=failures,checked=checked)
    extras.update({"budget.json":cov.encode(budget).decode()+"\n","observable.json":cov.encode(changed).decode()+"\n"})
    return dict(site=site,label=label,positive=stop is None,inputs=attempts,sidecars=extras,budget=budget,
                changed=changed,edits=edits,complete=edited)


def price(d):
    pkg=p.PACKAGES[d["site"]]
    author=meter.charge(pkg,d["edits"])
    union=meter.unions(d["complete"],author)
    total=Counter()
    roles={}
    for row in author.values():
        total.update(row["cost"])
        roles.setdefault(row["role"],Counter()).update(row["cost"])
    diff=sum(meter.spelling(e.remove)["tokens"] for e in d["edits"])
    attempted={k:meter.spelling(src) for k,src in d["inputs"].items()}
    return dict(scope=total,roles=roles,modules=author,perRoot=union,changedTokens=diff,generated=attempted,
                pricedAs="complete" if d["positive"] else "attempted input only")


def check_surface(site,audit,trace):
    """Do not let an earlier declaration replace a missing module or its own checks."""
    def parse(log):
        rows=[]
        for line in log.splitlines():
            if line.startswith("{"):
                data=json.loads(line)
                same(line,json.dumps(data,ensure_ascii=False,separators=(",",":"),sort_keys=True),"canonical Lean row")
                rows.append(data)
        return rows
    rows=parse(audit)
    selected=[line for line in audit.splitlines() if line.startswith("selected ")]
    same(selected,[SELECTED] if site=="scan" else [],"scan dictionary choice")
    registry=[r for r in rows if "registry" in r]
    same(registry,[dict(registry=k,entries=v) for k,v in REGISTRY.items()] if site=="unique" else [],
         "registration order")
    entries=[r for r in rows if "module" in r]
    same(len(rows),len(registry)+len(entries),"audit metadata")
    same(sorted(e["module"] for e in entries),sorted(m for m in p.PACKAGES[site] if m.startswith("Trial")),
         "module coverage")
    declarations={}
    expanded={}
    for e in entries:
        fields(e,"module imports declarations")
        need(isinstance(e["imports"],list) and all(type(x) is str for x in e["imports"]),"module imports")
        ds=e["declarations"]
        expanded[e["module"]]=dict(count=len(ds),typeNodes=0,valueNodes=0)
        for decl in ds:
            fields(decl,"name typeHash typeNodes valueNodes references")
            need(type(decl["name"]) is str and decl["name"] and type(decl["typeHash"]) is str and
                 decl["typeHash"].isdecimal() and type(decl["references"]) is list and
                 all(type(v) is str for v in decl["references"]),"declaration record")
            declarations.setdefault(decl["name"],[]).append(e["module"])
            for field in ("typeNodes","valueNodes"):
                expanded[e["module"]][field]+=intval(decl[field],int(field=="typeNodes"))
    for root in [x for group in ENDPOINTS[site].values() for x in group]:
        same(len(declarations.get(root,[])),1,"public declaration "+root)
    vcs=parse(trace)
    same(len(vcs),18 if site=="scan" else 0,"complete obligation trace")
    report=p.receipt(rows,vcs)
    return dict(surface=report,expanded=expanded,selected=selected)


def check_delta(site,reports,baseline):
    """Separate expected failures from positive price comparisons."""
    for item in reports:
        if not item["positive"]:
            need(item["blocked"] and item["reason"],"failed branch has no blocked suffix")
            continue
        same(item["surface"],baseline["surface"],"changed imports, types, registrations or conditions")
        for key in ("U.tokens","M.tokens"):
            same(baseline["prices"]["scope"][key]-item["prices"]["scope"][key],
                 item["prices"]["changedTokens"],"charge outside deletion")
        same(item["endpoints"],ENDPOINTS[site],"endpoints")


def reduction(site,arm,earlier,items):
    raw=batches(site,arm)
    same([(it["label"],it["positive"],it["reason"]) for it in items],
         [(lab,not any(e.failure for e in es),next((e.failure for e in es if e.failure),""))
          for lab,es in raw],"complete independent singleton slate")
    baseline=items[0] if arm=="original" else earlier[(site,"original")][0]
    check_delta(site,items,baseline)
    rejected=[]
    retained=[]
    if arm!="original":
        pool=items if arm=="one-removed" else earlier[(site,"one-removed")]
        for r in pool:
            (retained if r["positive"] else rejected).append(r["label"])
        need(rejected and retained,"missing one-entry contrast")
    if arm=="retained-union":
        same(retained,[e.label for e in raw[0][1]],"union differs from successful edits")
        same(sum(r["prices"]["changedTokens"] for r in pool if r["positive"]),
             items[0]["prices"]["changedTokens"],"inconsistent union price")
    return dict(retainedEdits=retained,requiredHints=rejected,union=arm=="retained-union",
                observations=sum(it["positive"] for it in items),attempts=len(raw))


def specs(folder,d,case,system):
    tools=system["tools"]
    label=d["label"]
    real=folder/label
    work=real/"objects"
    env=replay.env(work,system)
    lean=[tools["lean"]["path"],"-j1"]
    def step(name,argv,out=None,reason=""):
        return dict(name=name,argv=argv,cwd=str(ROOT),env=env,output=str(out) if out else None,reason=reason)
    yield step("support",[*lean,"--run",b.catalog.HASHES,str(work),*replay.support(case)])
    if label=="original":
        for mod,unit in case["native"].items():
            # The normal read-only importer validates a private copy of the checked translation.
            out=real/(mod+".lean")
            yield step("read-"+mod,[tools["importer"]["path"],"import",unit["files"][0],
                       str(out),"--name",unit["definition"],*unit["flags"]],out)
    for name in d["inputs"]:
        path=real/(name+".lean")
        obj=work/(name+".olean")
        opts=["--profile","-Dtrace.profiler=true","-Dtrace.profiler.useHeartbeats=true",
              "-Dtrace.profiler.threshold=100000","-Dtrace.profiler.output="+str(real/(name+".profile"))]
        yield step("compile-"+name,[*lean,"-R",str(real),*opts,"-o",str(obj),str(path)],
                   obj,d["budget"]["expected"].get(name,""))
    if d["positive"]:
        yield step("kernel",[tools["checker"]["path"],"-v",*d["budget"]["checked"]])


def command(root,src,slot,system):
    site,arm=slot["case"],slot["arm"]
    out="prune-"+slot["slot"]
    label,es=batches(site,arm)[0]
    d=design(site,label,es)
    # Use the first actual compiler action, not the supervisor, for the key.
    stage=next(s for s in specs(root/out,d,trials(site),system) if s["name"].startswith("compile-"))
    policy=dict(policy=key(slot),lane="serial",revision=src["commit"])
    return dict(keys=["slot/"+slot["slot"]],output=out,argv=stage["argv"],env=stage["env"],
                lane="serial",condition=None,revision=src["commit"],policy=key([policy]))


def proposals(root,src,slots,routes,matrix,system):
    confirmed=row_slots(matrix)
    offered={k:v for k,v in slots.items() if v["row"]=="prune"}
    same(list(offered),list(confirmed),"registered pruning key order")
    same(offered,confirmed,"changed pruning descriptors")
    jobs={}
    position=0
    for k,slot in confirmed.items():
        job=command(root,src,slot,system)
        jobs[k]=job
        if routes is not None:
            r=routes[k]
            same([r[f] for f in ("command","output","ordinal")],[key(job),job["output"],0],"approved prune job")
            need(position<intval(r["wave"],1),"prune jobs require ordered waves")
            position=r["wave"]
    return jobs,{}


def location(root,src):
    b.j.location(root,src)
    for rel,actual in [(SELF,__file__),(b.SELF,b.__file__)]:
        same(str(Path(actual).resolve()),str(ROOT/rel),"reader installation")
        same(src["files"][rel]["sha256"],digest(ROOT/rel),"controller revision")


def project(root,src,slots,routes=None):
    location(root,src)
    return proposals(root,src,slots,routes,cov.policies()[1],n.environment())


def approved(release,snapshot,plan,review,pin,root):
    routes=dict(cov.check(release,snapshot,plan,review,pin)["final"])
    lock=cov.read(review,pin)
    src=cov.read(snapshot,lock["snapshot"])["source"]
    _,matrix,panel=cov.policies()
    slots,_=cov.inventory(matrix,panel,lock["decisions"])
    return src,*project(root,src,slots,routes)


def setup(root,src,slot,job):
    location(root,src)
    roster=row_slots(cov.policies()[1])
    same(slot,roster["slot/"+slot["slot"]],"unapproved trial")
    system=n.environment()
    same(job,command(root,src,slot,system),"changed prune command")
    for tool in system["tools"].values():
        tool["sha256"]=digest(Path(tool["path"]).resolve(strict=True))
    files={f:digest(ROOT/f) for f in sources(list(roster.values()))}
    for f,sha in files.items():
        same(sha,src["files"][f]["sha256"],"input drift "+f)
    site=slot["case"]
    case=trials(site)
    leaves=[design(site,label,es) for label,es in batches(site,slot["arm"])]
    allmods=set(case["graph"])|{m for d in leaves for m in d["inputs"]}
    for prefix in system["roots"]:
        base=Path(prefix)
        need(base.is_dir() and not any(os.path.lexists(base/b.catalog.obj(m)) for m in allmods),"external shadow")
    pins=replay.support_pins(dict(cases={site:case}))
    return root/job["output"],leaves,dict(system=system,files=files,case=case,pins=pins,limits=LIMITS)


def stage(step,event,previous,end,log,artifact,expected=None):
    fields(event,"startNs endNs exit userUs systemUs peakKiB")
    a,c=intval(event["startNs"],1),intval(event["endNs"],1)
    need(previous<=a<c<=end and c-a<=LIMITS["seconds"]*10**9,"clock or timeout")
    for field in ("userUs","systemUs"):
        intval(event[field])
    need(intval(event["peakKiB"],1)<=LIMITS["rss_mib"]*1024,"memory cap")
    reason=step["reason"]
    same(event["exit"],1 if reason else 0,"wrong status "+step["name"])
    if reason:
        need(reason in log and ("error:" in log or "error(" in log),"missing first failure "+reason)
        need(not any(msg in log.lower() for msg in ("unknown module","unknown identifier","object file",
            "maximum recursion depth","maximum number of heartbeats","timeout","out of memory","panic")),
             "infrastructure rejection")
    else:
        need("error:" not in log,"unexpected compilation failure")
    before=None
    if step["name"].startswith("read-"):
        need(expected is not None,"unbound translation")
        same(artifact,expected,"changed translation")
        before=expected
    need(bool(artifact)==bool(step["output"] and not reason),"artifact on failure or missing object")
    if artifact is not None:
        need(re.fullmatch("[0-9a-f]{64}",artifact),"artifact hash")
    return dict(command=step,log=cov.digest(log.encode()),event=event,before=before,after=artifact)


def evidence(d,logs):
    """Require separate live controls and complete kernel output on each positive branch."""
    site=d["site"]
    names=list(d["inputs"])
    wanted=["compile-"+m for m in names]+(["kernel"] if d["positive"] else [])
    same(list(logs),wanted,"attempt coverage")
    expected=d["budget"]["expected"]
    for mod,reason in expected.items():
        need(reason in logs["compile-"+mod],"negative evidence "+mod)
    stop=next((e for e in d["edits"] if e.failure),None)
    item=dict(label=d["label"],positive=d["positive"],reason=stop.failure if stop else "",
              prices=price(d),blocked=d["budget"]["blocked"],rejections=expected,
              changedObservable=d["changed"],endpoints={})
    if stop:
        same(names[-1],stop.module,"first failure")
        return item
    same(sorted(logs["kernel"].splitlines()),
         sorted("replaying "+m for m in names if m not in expected),"kernel inventory")
    same(expected.get("Smuggled"),HIDDEN[site],"hidden registration failure")
    live=check_surface(site,logs["compile-"+site.title()+"Audit"],logs.get("compile-TrialScan",""))
    return {**item,**live,"endpoints":ENDPOINTS[site]}


def payload(d,case):
    out={m+".lean":s for m,s in d["inputs"].items()}
    out.update(d["sidecars"])
    if d["label"]=="original":
        for mod,unit in case["native"].items():
            out[mod+".lean"]=source(unit["source"])
    return out


def expected_hash(step,ctx):
    if step["name"].startswith("read-"):
        unit=ctx["case"]["native"][step["name"][5:]]
        return ctx["files"][unit["source"]]


def artifact(step):
    if step["output"] is not None:
        path=Path(step["output"])
        if os.path.lexists(path):
            need(path.resolve()==path and path.is_file() and path.stat().st_size>0,"nonregular or empty artifact")
            return digest(path)


def detail(folder,d,ctx,previous,end):
    real=folder/d["label"]
    case=ctx["case"]
    paths=payload(d,case)
    for rel,text in paths.items():
        need((real/rel).read_bytes()==text.encode(),"input drift "+rel)
    keep=set(paths)|{"objects/"+b.catalog.obj(m) for m in replay.support(case)}
    logs={}
    elapsed={}
    charges={}
    objects={}
    for step in specs(folder,d,case,ctx["system"]):
        name=step["name"]
        log=(real/(name+".log")).read_bytes().decode()
        child=real/(name+".json")
        row=cov.read(child,digest(child))
        entry=row["event"]
        actual=artifact(step)
        same(stage(step,entry,previous,end,log,actual,expected_hash(step,ctx)),row,"child "+name)
        previous=entry["endNs"]
        elapsed[name]=dict(entry,wallNs=previous-entry["startNs"])
        keep.update([name+".log",name+".json"])
        if actual:
            path=Path(step["output"])
            keep.add(str(path.relative_to(real)))
            objects[name]=path.stat().st_size
        if name=="support":
            replay.verify_support(log.splitlines(),case,real,ctx["pins"])
        elif name.startswith("compile-"):
            mod=name[8:]
            need(not any(w in log for w in ("declaration uses 'sorry'","sorryAx","PANIC")),"unfinished "+mod)
            logs[name]=log
            profile=real/(mod+".profile")
            stats=dict(metering=p.profile(log),windows=None)
            if profile.exists():
                keep.add(profile.name)
                stats["windows"]=meter.profile(profile)
            charges[mod]=stats
        elif name=="kernel":
            logs[name]=log
    replay.exact_dir(real,keep)
    need(all((real/rel).stat().st_nlink==1 for rel in keep),"aliased artifact")
    hashes={rel:digest(real/rel) for rel in sorted(keep)}
    details=evidence(d,logs)
    return dict(details,files=hashes,elapsed=elapsed,artifactBytes=objects,profile=charges),previous


def history(root,src,slot,system,pin,start):
    """Read the sealed prefix by path. A supervisor must also check all six stamps at join."""
    ancestors={}
    earlier={}
    prior=0
    for k,s in row_slots(cov.policies()[1]).items():
        if s==slot:
            need(prior<=start,"overlap with previous slot")
            return ancestors,earlier
        job=command(root,src,s,system)
        path=root/job["output"]/"receipt.json"
        sha=digest(path)
        raw=cov.read(path,sha)
        same([raw["review"],raw["command"],raw["slot"],raw["ancestors"]],
             [pin,key(job),s,ancestors],"receipt chain "+k)
        need(prior<=intval(raw["startNs"],1)<intval(raw["endNs"],1)<=start,"overlapping history")
        prior=raw["endNs"]
        pair=s["case"],s["arm"]
        same(raw["summary"],reduction(*pair,earlier,raw["items"]),"earlier experiment "+k)
        ancestors[k]=sha
        earlier[pair]=raw["items"]
    raise ValueError("slot outside manifest")


def record(folder,ctx,leaves,src,slot,job,pin,start,end):
    need(re.fullmatch(r"[0-9a-f]{64}",pin) and intval(start,1)<intval(end,1),"stamp")
    ancestors,earlier=history(folder.parent,src,slot,ctx["system"],pin,start)
    prev=start
    items=[]
    for d in leaves:
        item,prev=detail(folder,d,ctx,prev,end)
        items.append(item)
    summary=reduction(slot["case"],slot["arm"],earlier,items)
    times=[e for it in items for e in it["elapsed"].values()]
    elapsed={k:sum(e[k] for e in times) for k in ("userUs","systemUs","wallNs")}
    elapsed.update(durationNs=end-start,otherNs=end-start-elapsed["wallNs"],
                   peakKiB=max(e["peakKiB"] for e in times),children=len(times))
    need(elapsed["otherNs"]>=0,"clock conservation")
    whole={f:n.lex((ROOT/f).read_text(),Path(f).suffix)
           for f in ctx["files"] if Path(f).suffix in (".lean",".py",".hpp",".cpp")}
    return dict(wholeFiles=whole,schema="theseus.pruning/1",review=pin,command=key(job),slot=slot,ancestors=ancestors,
                inputs=ctx,startNs=start,endNs=end,elapsed=elapsed,items=items,summary=summary)


def produce(root,src,slot,job,pin,invoke,clock=time.monotonic_ns):
    """Invoke exactly once per attempted step, retaining status 1 for required failures."""
    start=clock()
    folder,leaves,ctx=setup(root,src,slot,job)
    case=ctx["case"]
    folder.mkdir(mode=0o700)
    prior=start
    pending="prerequisites"
    try:
        history(root,src,slot,ctx["system"],pin,start)
        for d in leaves:
            real=folder/d["label"]
            real.mkdir()
            work=real/"objects"
            work.mkdir()
            for rel,text in payload(d,case).items():
                with (real/rel).open("xb") as f:
                    f.write(text.encode())
            replay.stage(work,case,ctx["pins"])
            for step in specs(folder,d,case,ctx["system"]):
                name=step["name"]
                pending=d["label"]+"/"+name
                expected=expected_hash(step,ctx)
                same(artifact(step),expected,"artifact at launch")
                log=real/(name+".log")
                launch={k:v for k,v in step.items() if k!="reason"}
                launch=json.loads(json.dumps(dict(launch,limits=LIMITS)))
                with log.open("xb") as f:
                    left=clock()
                    result=invoke(launch,f)
                    right=clock()
                fields(result,"exit userUs systemUs peakKiB")
                raw=log.read_bytes().decode()
                ev=dict(result,startNs=left,endNs=right)
                row=stage(step,ev,prior,right,raw,artifact(step),expected)
                replay.publish(real/(name+".json"),row)
                if name=="support":
                    replay.verify_support(raw.splitlines(),case,real,ctx["pins"])
                prior=right
        pending="reconcile"
        end=clock()
        report=record(folder,ctx,leaves,src,slot,job,pin,start,end)
        same(setup(root,src,slot,job)[2],ctx,"unstable inputs")
        replay.publish(folder/"receipt.json",report)
    except BaseException as error:
        replay.publish(folder/"failed.json",dict(startNs=start,endNs=clock(),pending=pending,
                                                error=type(error).__name__))
        raise
    return dict(command=key(job),startNs=start,endNs=end,exit=0,sha256=digest(folder/"receipt.json"))


def check(root,src,slot,job,pin,before):
    folder,leaves,ctx=setup(root,src,slot,job)
    fields(before,"command startNs endNs exit sha256")
    same([before["command"],before["exit"]],[key(job),0],"controller stamp")
    same(sorted(f.name for f in folder.iterdir()),sorted(["receipt.json",*(d["label"] for d in leaves)]),
         "folder inventory")
    path=folder/"receipt.json"
    need(path.stat().st_nlink==1,"aliased pruning receipt")
    saved=cov.read(path,before["sha256"])
    live=record(folder,ctx,leaves,src,slot,job,pin,before["startNs"],before["endNs"])
    same(saved,live,"pruning receipt")
    same(setup(root,src,slot,job)[2],ctx,"unstable inputs")
    same(digest(path),before["sha256"],"changed evidence")
    return dict(status="prune-projection",acceptance=False,newBodyCredits=0,observation=before["sha256"],
                **{k:live[k] for k in ("slot","ancestors","summary","elapsed","items","wholeFiles")})


def combine(root,src,slots,jobs,pin,stamps):
    """Bind the receipt chain to independently authenticated supervisor stamps."""
    roster=row_slots(cov.policies()[1])
    same({k:v for k,v in slots.items() if v["row"]=="prune"},roster,"roster")
    expected={}
    summaries={}
    for k,slot in roster.items():
        result=check(root,src,slot,jobs[k],pin,stamps[k])
        same(result["ancestors"],expected,"supervisor prefix "+k)
        expected[k]=result["observation"]
        summaries[k]=result["summary"]
    need(sum(v["union"] for v in summaries.values())==2,"both unions")
    return dict(status="prune-comparison",acceptance=False,newBodyCredits=0,roots=expected,summary=summaries)
