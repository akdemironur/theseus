"""Manifest comparisons only. Supervised one-slot trials, independent evidence reader."""
from importlib.util import module_from_spec, spec_from_file_location
import os
from pathlib import Path
import re
import sys
from time import monotonic_ns
from types import SimpleNamespace as NS

import b1_apps as base
import b1_coverage as coverage
import b1_diagnose as diag
from b1_apps import ROOT, V, T, KERNEL, get, same, need, encode, digest, key, file, direct, parse

SELF = V/"b1_traversal.py"
SCHEMA = "theseus.b1-traversal/1"
TERMS = V/"stress/Terms.lean"
TAIL = "TraversalAudit"
SCOPE = {
    "joint": (["scan","drain","partial"],
              ["manual-plan","constructor","separate","joint","hand-cost","hand-ownership"],
              "annotated",["joint","traversal","indexed","operation","link","witness"]),
    "combine": (["iterator","owner-gate"],
                ["eager","direct-replay","structural","normalized","named-tail","typed-join",
                 "structural-normalized","normalized-join","all"],
                "domain-assisted",["denotation","normalization","join","operation"])
}
TRIALS = [(r,c,arm) for r,(cases,arms,_,_) in SCOPE.items() for c in cases for arm in arms]
AUDIT = "tests.framework.AuditParts"
P = "tests.framework.partial."
SEP = P+"Separate"
LIB = P+"Library"
TABLE = P+"JointAudit"
OWNER = "MixOwner"
ITER = "MixIterator"
MIX = {
    "iterator": (ITER,["Eager","Replay","Structural","Normalized","Named","Join","CheckedShare","SharedJoin","All"]),
    "owner-gate": (OWNER,["Eager","Replay","Structural","Normalized","Named","Joined","StructuralNormalized","NormalizedJoin","All"])
}
N = "Theseus.Tests."
WA = N+"JointPartial.Witness."
A = "Theseus.Framework."
S = A+"SeparateLoop."
J = A+"JointLoop.Model."
O = "IteratorJoin."
M = O+"Mix."
DOTTED = ("KernelDeps AuditModules AuditParts JointLoop JointDrain PhysicalDrain PhysicalSearch "
          "PhysicalControls partial.Library partial.Local partial.Model partial.Check partial.Witness "
          "partial.Controls partial.Separate partial.Manual partial.Explicit partial.JointAudit partial.RouteControls")
PLAIN = ("JoinGate JoinOwner JoinOwnerCompare JoinIterator JoinIteratorControls JoinSaved JoinIteratorLink "
         "MixIteratorCut MixIteratorCore MixIteratorInline MixIteratorLinks MixIteratorAudit "
         "MixOwnerCertificate MixOwnerMethod MixOwnerControls MixOwnerAudit")
SOURCE = {**{m:Path(file(m)) for m in ["tests.framework."+s for s in DOTTED.split()]},
          **{m:T/"plan"/file(m) for m in PLAIN.split()+[pre+n for pre,ss in MIX.values() for n in ss]}}
HEADER = "tests/framework/partial/list.hpp"
POLICY = "e40fd46924a5106772221b51739c8cfbda4140d2268021b2c0377cc9a8b239fd"


def identity(src):
    # Pin the actual template bytes and policy dependencies independently of the receipt.
    paths = [*SOURCE.values(),TERMS,BODIES,base.INSPECT,diag.METER,HEADER,*diag.NATIVE["owner-gate"][2:],
             "Theseus/Library/IntList/Action.lean", "Theseus/Frontend/Import.lean",
             *(Path("Theseus/Framework")/file(m) for m in
               ("JointLoop","JointAgreement","SeparateLoop","Join","Reconstruction","Normalize","SeparationPlan"))]
    return key({str(f):digest(get(src,f)) for f in paths})


def roster(src):
    same(identity(src),POLICY,"traversal proof policy")
    for mod,rel in ((sys.modules[__name__],SELF),(base,base.SELF),(diag,diag.SELF),(coverage,V/"b1_coverage.py")):
        need(Path(mod.__file__).resolve()==ROOT/rel,"adapter origin")
        get(src,rel)
    for f in (V/"b1_order.py",V/"matrix/plan.json",*diag.LAKE[1:]):
        get(src,f)
    same(get(src,"lean-toolchain").decode().strip(),base.TOOL,"toolchain")


def controls(case):
    if case=="iterator":
        return {"proof:lost-alternative":O+"Observed.noLostAlternative",
                "replay:corrupted-index":M+"wrongIndex"}
    if case=="owner-gate":
        return {"proof:lost-alternative":OWNER+".rejectLostOrder",
                "replay:corrupted-index":OWNER+".rejectPointee"}
    extra={
        "partial":{"proof:crossed-transition":N+"JointAudit.wrongEndpoint",
                   "proof:lost-suffix":WA+"lostSuffixRejected"},
        "scan":{"proof:unpaid-positive-rank-stop":N+"PhysicalControls.unpaid"},
        "drain":{"proof:missing-tombstone":N+"JointAudit.missingTombstone"}
    }
    return {"proof:stale-generation-equal-cost":WA+"staleRejected",
            "proof:extra-terminal-slot":WA+"extraGuardRejected", **extra[case]}


def row_keys(slots):
    found=[k for k,s in slots.items() if s["row"] in SCOPE and s["protocol"]=="compare"]
    expected=[]
    for r,c,arm in TRIALS:
        _,arms,inp,replay=SCOPE[r]
        ident=dict(row=r,case=c,arm=arm,trial=1,order=arms.index(arm),protocol="compare",
                   size=None,history=None,edit=None,output="first")
        h=key(ident)
        k="slot/"+h
        expected.append(k)
        s=slots[k]
        same({n:s[n] for n in ident},ident,"slot identity")
        same([s["slot"],s["lane"],s["condition"],s["input"],s["controls"],s["replay"]],
             [h,"serial",None,inp,list(controls(c)),replay],"slot policy")
    same(found,expected,"matrix comparison order")
    return expected


def rows(slots):
    return [slots[k] for k in row_keys(slots)]


def selected(s):
    case,i=s["case"],s["order"]
    if case in MIX:
        pre,suffix=MIX[case]
        tag=suffix[i]
        name=(M+"run"+tag if case=="iterator" else OWNER+"."+
              (tag[0].lower()+tag[1:] if i!=8 else "combined"))
        return pre+tag,name
    family=case.capitalize()
    if i<2:
        tag=["Manual","Explicit"][i]
        return P+tag,N+tag+"."+{"scan":"scan","drain":"clear","partial":"untilKey"}[case]
    return SEP,N+"Separate."+family+"."+["independent","joint","handCost","handOwnership"][i-2]


def jobs(root,src,slots):
    need(root.is_dir() and root.is_absolute() and root.resolve(strict=True)==root
         and not root.is_relative_to(ROOT) and not re.search(r"[\s:\\{}]",str(root)),"output directory")
    need(sys.flags.isolated and sys.dont_write_bytecode,"use python3 -IB")
    roster(src)
    out=[]
    for s in rows(slots):
        output="walk-"+s["slot"]
        policy=key([dict(revision=src["commit"],lane="serial",policy=key(s))])
        out.append(dict(output=output,keys=["slot/"+s["slot"]],lane="serial",condition=None,
                        revision=src["commit"],policy=policy,env=base.env(root/output/"work"),
                        argv=[str(KERNEL),"-v",selected(s)[0]]))
    return out


def routes(slots,commands,reviewed):
    last={}
    for k,j in zip(row_keys(slots),commands,strict=True):
        r=reviewed[k]
        same([j["keys"],r["output"],r["ordinal"],r["command"]],[[k],j["output"],0,key(j)],"owner")
        row=slots[k]["row"]
        need(r["kind"] in ("driver","additional") and type(r["wave"]) is int
             and r["wave"]>last.get(row,0),"serial route")
        last[row]=r["wave"]


def approved(release,snapshot,plan,review,pin,root):
    final=dict(coverage.check(release,snapshot,plan,review,pin)["final"])
    lock=coverage.read(review,pin)
    src=coverage.read(snapshot,lock["snapshot"])["source"]
    _,matrix,panel=coverage.policies()
    slots,_=coverage.inventory(matrix,panel,lock["decisions"])
    commands=jobs(root,src,slots)
    routes(slots,commands,final)
    return src,slots,commands


def lines(src,m,lo,hi=None):
    data=get(src,SOURCE[m]).decode().splitlines(True)
    need(1<=lo<=(hi or len(data))<=len(data),"projection "+m)
    return "".join(data[lo-1:hi])


def singleton(src,m,start,i):
    row=lines(src,m,start+i,start+i).rstrip()
    need(row[-1] in ",]","audit selection")
    return row[:-1]+"]\n"


def combine(src,s):
    """Keep a single open arm. Assemble the existing downstream link and audit after it."""
    case,i=s["case"],s["order"]
    mod,claim=selected(s)
    if case=="owner-gate":
        audit=OWNER+"Audit"
        # GateJoin.direct supplies the target. Its proof is forbidden in every arm.
        text=(f"import {mod}\nimport JoinOwnerReference\n"+lines(src,audit,10,24)+
              singleton(src,audit,25,i)+lines(src,audit,34))
        # The named strategy only needs namedGate/namedTail. Move the old
        # completed callers out of its imports and keep those in the audit.
        named="JoinOwnerCompare"
        tools=lines(src,"JoinOwner",1,3)+lines(src,named,2,60)+"end GateJoin\n"
        old=("import JoinOwner\nimport JoinOwnerCompare\n"+lines(src,named,4,7)+lines(src,named,61))
        return {named:tools,"JoinOwnerReference":old,audit:text},audit,[claim,OWNER+".recover"]
    audit=ITER+"Audit"
    link=ITER+"Links"
    links=f"import {mod}\n"+lines(src,link,10,25)+lines(src,link,26+3*i,27+3*i)+lines(src,link,53)
    suffix=MIX[case][1][i]
    # Re-bind the eager statement, without copying its proof or importing a sibling.
    reference=lines(src,ITER+"Eager",2,14)
    need(reference.endswith(" := by\n"),"iterator goal")
    reference=reference[:-4].replace("theorem runEager","private theorem expected") + (
        f" run{suffix} spec h ptrOK\nend IteratorJoin.Mix\n")
    text=(lines(src,audit,1,3)+"import MixIteratorCut\nimport MixIteratorInline\n"+reference+
          lines(src,audit,5,7)+lines(src,audit,8+i*2,9+i*2)+lines(src,audit,26,31)+
          singleton(src,audit,32,i)+lines(src,audit,41,75)+
          lines(src,audit,76,76).replace("``runEager","``expected")+lines(src,audit,77,89)+
          lines(src,audit,90,94).replace("``run","`IteratorJoin.Mix.run")+lines(src,audit,95))
    # The old packet proof and framed caller are references, downstream
    # of the selected open arm. Restore both before the original link.
    inv,saved,install="JoinIterator","JoinSaved","JoinIteratorLink"
    cuts={inv:lines(src,inv,1,187)+lines(src,inv,194),
          saved:lines(src,saved,1,41)+lines(src,saved,62),
          install:(lines(src,install,1,3)+lines(src,inv,8,11)+lines(src,inv,81,83)+
                   lines(src,inv,188)+lines(src,saved,5,13)+lines(src,saved,42)+lines(src,install,4)),
          link:links,audit:text}
    return cuts,audit,[claim,M+"link"+suffix,O+"Observed.wrongIndex",O+"Observed.noSilentPublication"]


# Half-open intervals in the pinned files, indexed by the real operation.
PARTS={
    "scan":((38,43,64,90),(183,194,229,234,240,245,249),(115,121),(14,20)),
    "drain":((92,96,113,132),(251,254,299,304,310,315,317),(121,126),(20,25)),
    "partial":((134,138,160,181),(319,331,364,369,374,379,383),(126,131),(25,30))
}
DIRECT=[N+n for n in ("JointSearch.invoke","JointDrain.clear","JointPartial.drainUntil")]


def traversal(src,s):
    """No other route in Separate, Manual or Explicit. Preserve original open proof texts."""
    case,i=s["case"],s["order"]
    target,claim=selected(s)
    family=case.capitalize()
    (lo,num,own,end),ad,manual,explicit=PARTS[case]
    use_num=i in (0,1,4)
    use_own=i in (0,1,5)
    search,drain,part,witness=("tests.framework.JointLoop","tests.framework.JointDrain",P+"Check",P+"Witness")
    basis={"scan":search, "drain":drain, "partial":part}[case]
    # Keep the effects for this operation. Witnesses are downstream only.
    support=lines(src,SEP,1,2)+f"import {basis}\n"+lines(src,SEP,10,17)
    if use_own:
        support+=lines(src,SEP,19,37)
    if use_num or use_own:
        support+=lines(src,SEP,lo,num-1)
        if use_num:
            support+=lines(src,SEP,num,own-1)
        if use_own:
            support+=lines(src,SEP,own,end-1)
        support+=lines(src,SEP,end,end)
    support+=lines(src,SEP,ad[0],ad[1 if i==3 else 2]-1)
    cuts={}
    # No rival completed invocation in the selected module's closure.
    if case=="scan" and i!=3:
        cuts[search]=lines(src,search,1,193)+"end Theseus.Tests.JointSearch\n"
    if case in ("drain","partial") and not (case=="drain" and i==3):
        cuts[drain]=lines(src,drain,1,306)+lines(src,drain,352,354)+lines(src,drain,356)
    if case=="partial" and i!=3:
        cuts[part]=lines(src,part,1,99)+lines(src,part,137)
        # The independent check of the original witness still needs drainUntil.
        cuts[P+"Completion"]=f"import {part}\n"+lines(src,part,6,17)+lines(src,part,100)
        cuts[witness]=f"import {P}Completion\n"+lines(src,witness,2)
    if i<2:
        x,y=manual if i==0 else explicit
        cuts[target]=lines(src,target,1,114 if i==0 else 13)+lines(src,target,x,y-1)+(
            "end Theseus.Tests."+("Manual" if i==0 else "Explicit")+"\n")
    else:
        k={2:2,3:5,4:3,5:4}[i]
        support+=lines(src,SEP,ad[k],ad[k+1]-1)
    cuts[SEP]=support+f"end {family}\nend Theseus.Tests.Separate\n"
    evidence="TraversalCases"
    script=f"import {target}\nimport {AUDIT}\nimport {P}Controls\nimport Theseus.Framework.JointAgreement\n"
    names=[claim,WA+"matched",WA+"paidStop",WA+"missingSupport",WA+"incompatible",
           WA+"partialRun",WA+"completeRun",WA+"emptyRun",WA+"Initial.issue",WA+"Initial.invoke"]
    if case=="scan":
        script+="import tests.framework.PhysicalControls\n"
        names.append(N+"JointSearch.stopNonempty")
    script+=lines(src,TABLE,11,47)
    if case=="drain":
        script+="""
theorem missingTombstone {m out : Memory} {s : IntList.Site} {xs : List IntList.Node}
    {j : Nat} (old : IntList.inside xs j) (bad : out.blocks[j]? ≠ some none) :
    ¬IntList.Effect m out s xs .clear := fun h => bad (h.freed j old)
"""
    script+="end Theseus.Tests.JointAudit\n"
    names.extend([N+"JointAudit.firstOnly",N+"JointAudit.finalOnly"])
    if i==0:
        script+=lines(src,P+"RouteControls",8,52)+"end Theseus.Tests.RouteControls\n"
        names.extend(N+"RouteControls."+a for a in ["stalledRejected","frozenRejected","repaired"])
    if case=="partial" and i!=3:
        # Witness scripts stay downstream. The ablations each have a genuine
        # unsolved field followed by a hand repair at the positive-rank stop.
        script+=lines(src,SEP,10,17)+lines(src,SEP,386,420)
        if i>=2:
            start,finish={2:(421,425),4:(427,437),5:(438,446)}[i]
            script+=lines(src,SEP,start,finish)
            names.append(N+"Separate.Cases."+{2:"three",4:"withoutCost",5:"withoutOwnership"}[i])
        script+="end Cases\nend Theseus.Tests.Separate\n"
        if i<2:
            script+=lines(src,target,6,11)+lines(src,target,131 if i==0 else 30,141 if i==0 else 50)
            ns=N+("Manual" if i==0 else "Explicit")
            script+="end "+ns+"\n"
            names.append(ns+".three")
    script+="namespace Theseus.Tests\nopen Library\n"
    want={"scan":"{p : Program} : Separate.Scan.Target p",
          "drain":"{p : Program} (link : Header.Linked IntList.library p) : Applications.Nodes.Offers p .clear",
          "partial":": Separate.Partial.Target"}[case]
    script+=f"example {want} := {claim}"+(" link" if case=="drain" else "")+"\nend Theseus.Tests\n"
    cuts[evidence]=script
    return cuts,evidence,names


def name_list(names):
    return "["+",".join("`"+x for x in names)+"]"


def dependencies(s):
    """Single-root requirements from JointAudit and the original Manual/Explicit audits."""
    case,i=s["case"],s["order"]
    k=list(PARTS).index(case)
    family=N+"Separate."+case.capitalize()+"."
    used=[N+["JointSearch","JointDrain","JointPartial"][k]+".laws"]
    hidden=[N+"JointPartial.Witness",N+"PhysicalControls",N+"Separate.Cases",
            A+"Physical", "Theseus.run","Theseus.initial_sound"]
    combined=[J+"Laws."+n for n in ("rule","atTest","advance","stop")]+[J+"chargeMove",J+"chargeStop"]
    both=[S+"inferCosts",S+"inferResources"]
    if i==3:
        return hidden+[S[:-1],*(x for x in DIRECT if x!=DIRECT[k])],used+[DIRECT[k],*combined]
    hidden+=DIRECT+combined
    used+=[family+"realize",S+"Run.rule",S+"Resources.history"]
    for n in ["byHandCost","byHandOwn"]:
        j=["byHandCost","byHandOwn"].index(n)
        automatic=i in ((2,5),(2,4))[j]
        used.append(both[j] if automatic else family+n)
        hidden.append(family+n if automatic else both[j])
    if i==0:
        hidden.extend([S+"combine",S+"Costs.execute"])
        used.extend([A+"VC.Plan.run",N+"Manual.run",N+"Manual.enterTest"])
    else:
        used.extend([S+"combine",S+"Costs.execute"])
    return hidden,used


def close(src,s):
    cuts,audit,claims=(combine if s["row"]=="combine" else traversal)(src,s)
    root,claim=selected(s)
    claims.extend(controls(s["case"]).values())
    claims=list(dict.fromkeys(claims))
    text=f"import {audit}\nopen Lean Theseus.Tests\n"
    text+="".join("#print axioms "+n+"\n" for n in claims)
    if s["row"]=="joint":
        text+="open Theseus.Framework Theseus.Framework.SeparateLoop\n"
    text+="set_option maxHeartbeats 32000000 in\nrun_cmd Lean.Elab.Command.liftCoreM do\n  let env ← getEnv\n"
    text+=f"  checkPass env {name_list(claims)} [`sorryAx,`Lean.ofReduceBool] []\n"
    if s["row"]=="joint":
        banned,used=dependencies(s)
        text+=f"  checkPass env [`{claim}] {name_list(banned)} {name_list(used)}\n"
        text+=lines(src,SEP,500,510)
    text+=f'  logInfo "traversal {s["slot"]} {claim} checked"\n'
    cuts[TAIL]=text
    return {k:v.encode() for k,v in cuts.items()},claims


def loader(path):
    spec=spec_from_file_location("_walk_"+path.stem,ROOT/path)
    result=module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


BODIES=V/"stress/bodies.py"


def plan(src,s):
    mod,claim=selected(s)
    cuts,claims=close(src,s)
    a=NS(meter=loader(Path(diag.METER)),spans={},bodies=loader(BODIES))
    inputs={}
    trans={}
    prices={}
    case=s["case"]
    if case=="owner-gate":
        module,decl,path,header=diag.NATIVE[case]
        trans[module]=[file(module),decl,["case.cpp",header],["--link",header,"--declarations"],None]
        inputs["fixture/case.cpp"]=get(src,path)
        inputs["fixture/"+header]=get(src,header)
    order=[]
    parents={}
    def visit(m):
        if m in order or m.split(".")[0] in ("Lean","Std","Theseus","Iris","Init"):
            return
        need(m not in parents,"cyclic module "+m)
        if m in trans:
            parents[m]=[]
        else:
            data=cuts[m] if m in cuts else get(src,SOURCE[m])
            parents[m]=re.findall(r"^import ([\w.]+)[ \t]*$",data.decode(),re.M)
            need(parents[m],"missing imports "+m)
            for name in parents[m]:
                visit(name)
            path="derived/"+file(m) if m in cuts else str(SOURCE[m])
            role=("parent" if m==mod else "audit" if mod in order else
                  "generated" if m==LIB else "support")
            prices[m]=base.priced(a,path,data,role,case)
            inputs[file(m)]=data
        order.append(m)
    visit(mod)
    primary=order.copy()
    visit(TAIL)
    need(set(cuts)<=set(order) and all(n==mod or n not in order for n in
        [prefix+tag for prefix,tags in MIX.values() for tag in tags]),"extra arm or detached audit")
    if LIB in order:
        trans[LIB]=[file(LIB),N+"JointPartial.program",[HEADER],["--library","--declarations"],
                    digest(inputs[file(LIB)])]
    return NS(s=s,mod=mod,claim=claim,claims=claims,order=order,parents=parents,targets=[mod],case=case,
              primary=primary,trans=trans,prices=prices,inputs=inputs,a=a)


def steps(folder,job,p):
    work=folder/"work"
    for st in diag.steps(folder,job,p):
        name=st["name"]
        if name=="write-"+LIB:
            continue  # the header translation is tracked. Check the copied bytes read-only.
        yield st
        if name=="closure-"+p.mod:
            # This audit imports the target. Its closure must cover every fresh helper.
            other=dict(st,name="closure-"+TAIL,argv=st["argv"].copy())
            other["argv"][-1]=TAIL
            other["argv"][4]=str(folder/"logs"/(other["name"]+".rss"))
            yield other
            measured=term_modules(p)
            cmd=[base.CLOCK,"-f","%M","-o",folder/"logs/terms.rss",base.LEAN,"-j1","--run",
                 ROOT/TERMS,*[work/file(n,".olean") for n in measured]]
            yield dict(st,name="terms",argv=list(map(str,cmd)))


def term_modules(p):
    # Exclude generated translations and downstream controls from this structural
    # measure. The compilation, objects and replay of all modules are charged.
    return [m for m in p.primary if m not in p.trans and m!="tests.framework.KernelDeps"]


def term_report(p,work,raw):
    found={}
    root=None
    for m,line in zip(term_modules(p),raw.splitlines(),strict=True):
        j=parse(line)
        same(sorted(j),["declarations","imports","path"],"term columns")
        same(j["path"],str(work/file(m,".olean")),"observer path")
        deps=j["imports"]
        need(type(deps) is list and all(type(x) is str for x in deps) and
             [x for x in deps if x!="Init"]==p.parents[m],"observer imports "+m)
        items=j["declarations"]
        for entry in items:
            same(sorted(entry),["body","name","theorem","type"],"declaration")
            if entry["name"]==p.claim:
                need(m==p.mod and entry["theorem"] is True and root is None,"endpoint owner")
                root=entry
        found[m]=p.a.bodies.measure(items)
    need(root and root["body"],"missing endpoint")
    # Count every value in the selected local proof modules, even when the
    # endpoint is a small application of a large auxiliary theorem. Scope
    # identity for distinct expressions resets at the declaration boundary.
    bodies={key:sum(row["bodies"][key] for row in found.values())
            for key in ("occurrences","distinctSum")}
    main=p.a.bodies.charge([root["body"]])
    others={key:n-main[key] for key,n in bodies.items()}
    need(0<=others["distinctSum"]<=others["occurrences"],"inconsistent companion size")
    return dict(modules=found,endpoint=root,localBodies=bodies,otherBodies=others)


def marker(p):
    return f'traversal {p.s["slot"]} {p.claim} checked'


def audit(p,raw):
    # This final, otherwise silent module rechecks assumptions transitively.
    rows=iter(raw.decode().splitlines())
    reports={}
    for name in p.claims:
        label="'"+name+"' "
        line=next(rows,"")
        need(line.startswith(label),"axiom report "+name)
        body=line[len(label):]
        used=[]
        if body!="does not depend on any axioms":
            while not body.endswith("]"):
                extra=next(rows,"")
                need(extra.startswith(" "),"axiom continuation")
                body+=extra
            need(re.fullmatch(r"depends on axioms: \[[\w., ]+\]",body),"axiom syntax")
            used=[x.strip() for x in body.split("[")[1][:-1].split(",")]
            need(len(used)==len(set(used)) and set(used)<=base.AXIOMS,"axiom boundary")
        reports[name]=used
    same(list(rows),[marker(p)],"audit completion")
    return reports


def details(p,log,auditlog,metrics):
    info={"recipeNodes":None,"normalization":None,"search":None,"strategy":None}
    i=p.s["order"]
    if p.case not in MIX:
        info["derivation"]=["manual","constructor","separate","joint","hand-cost","hand-ownership"][i]
        return info
    serial=p.case=="owner-gate"
    # These are source script indices. They are priced separately from
    # recipe nodes and expression counts. The actual checked theorem and
    # call multiplicities are audited by the projected original audit.
    info["resourceScript"]=None
    if i in (2,6,8):
        info["resourceScript"]=(dict(indices=[0],sites=3) if serial else dict(indices=[2,0],sites=1))
    text=p.inputs[file(p.mod)].decode()
    routes=re.findall(r"^\s*\| \[([0-9,]*)\] (\d+) =>",text,re.M)
    expected=([("", "1"),("0","3"),("0,0","0"),("0,1","0"),("0,2","0")] if serial else
              [("","2"),("0","0"),("1","0")])
    need(routes==(expected if i in (1,8) else []),"explicit recipe topology")
    if routes:
        info["recipeNodes"]=len(routes)
    norm=[x for x in log.splitlines() if x.startswith("normalize ")]
    same(len(norm),int(i in (3,6,7,8)),"missing or duplicate normalization")
    if norm:
        header,sep,extra=norm[0].partition(" sharing=true ")
        need(sep and p.claim in header,"normalization origin")
        x=parse(extra)
        need(set(x)==set("visited depth binders scopes eligible distinct hits reused mismatches".split())
             and all(type(v) is int and v>=0 for v in x.values())
             and x["visited"]>=x["eligible"]==x["distinct"]+x["hits"] and x["reused"]==x["hits"]
             and x["depth"]>0 and x["scopes"]>0,"normalization accounting")
        info["normalization"]=x
    imports=[x for x in auditlog.splitlines() if x.startswith(("owner-imports ","iterator-imports "))]
    need(len(imports)==1,"missing strategy evidence")
    main=metrics["closure-"+p.mod]
    if serial:
        m=imports[0].removeprefix("owner-imports ")
        x=parse(m)
        expected=sorted(set(p.primary)-{p.mod})
        same(sorted(x["support"]),expected,"owner local imports")
        same(x,dict(arm=p.claim,closure=main["size"]-1,project=len(main["sdk"]),support=x["support"]),
             "owner import closure")
        info["strategy"]=x
        seq=[]
        for line in log.splitlines():
            if not line.startswith("owner-cost "):
                continue
            event=re.fullmatch(r"owner-cost (\w+) ns=(\d+) beats=(\d+) goals=(\d+)",line)
            need(event,"owner timing format")
            label,ns,hb,goals=event.groups()
            seq.append(dict(stage=label,ns=int(ns),beats=int(hb),goals=int(goals)))
        labels=[("entry",1),("search",3),("split",0),("split",0),("split",0)]
        if routes:
            labels.append(("recipe",0))
        if norm:
            labels.append(("sharing",0))
        # Lean may print nested messages by position. Validate the multiset
        # and preserve observed order. Recipe and sharing include their children.
        need(sorted((x["stage"],x["goals"]) for x in seq)==sorted(labels),"owner stages")
        elapsed=sum(x["ns"] for x in seq if x["stage"] in ("entry","search","split"))
        for label in ("recipe","sharing"):
            for x in seq:
                if x["stage"]==label:
                    need(x["ns"]>=elapsed,"nested timing "+label)
                    elapsed=x["ns"]
        need(0<elapsed<=metrics["compile-"+p.mod]["elapsedNs"],"overcharged tactic")
        info["search"]=seq
    else:
        same(imports,[f"iterator-imports {p.mod} {main['size']-1}"],"iterator import closure")
        info["strategy"]=imports[0]
    return info


def log_bytes(folder,name,ext="stdout"):
    return direct(folder/"logs"/(name+"."+ext)).read_bytes()


def review(src,prepared,folder,job,p,records,lo,hi):
    need(type(lo) is type(hi) is int and 0<lo<hi,"controller clock")
    files={"work/"+f for f in p.inputs}
    for f,data in p.inputs.items():
        need(direct(folder/"work"/f).read_bytes()==data,"changed input "+f)
    previous=lo
    prices=dict(p.prices)
    metrics={}
    plain=NS(order=p.order,targets=[])
    for step,raw in zip(steps(folder,job,p),records,strict=True):
        name=step["name"]
        need(name not in metrics,"duplicate stage")
        if name in ("read-Program","write-Program"):
            cost=diag.native(src,p,folder,step,raw,previous,hi)
            if name=="read-Program":
                same(cost["generated"],metrics["write-Program"]["generated"],"native readback")
                prices["Program"]=cost["generated"]
        elif name=="terms":
            start,end=raw["startNs"],raw["endNs"]
            need(type(start) is type(end) is int and previous<=start<end<=hi and
                 end-start<=240*10**9,"observer time")
            same(raw,base.capture(folder,step,start,end,0),"observer capture")
            rss=log_bytes(folder,name,"rss")
            need(not log_bytes(folder,name,"stderr") and re.fullmatch(rb"[1-9][0-9]*\n",rss),"observer")
            cost=dict(elapsedNs=end-start,peakKiB=int(rss),
                      report=term_report(p,folder/"work",log_bytes(folder,name)))
        else:
            state=plain if name.startswith("compile-") else p
            cost=base.gate(src,prepared,folder,state,p.a,step,raw,previous,hi)
        metrics[name]=cost
        files.update(raw["files"])
        previous=raw["endNs"]
    same(metrics["closure-"+p.mod]["local"],sorted(p.primary),"measured scope")
    same(metrics["closure-"+TAIL]["local"],sorted(p.order),"downstream scope")
    same(sorted(m for x in metrics.values() for m in x.get("replayed",[])),sorted(p.order),"replay")
    same(sorted(prices),sorted(p.order),"source charges")
    def output(mod):
        return log_bytes(folder,"compile-"+mod)
    checks=audit(p,output(TAIL))
    aux=MIX[p.case][0]+"Audit" if p.case in MIX else TAIL
    info=details(p,output(p.mod).decode(),output(aux).decode(),metrics)
    extra=[HEADER] if LIB in p.order else ([*diag.NATIVE["owner-gate"][2:]] if p.case=="owner-gate" else [])
    for path in extra:
        prices[path]=base.priced(p.a,path,get(src,path),"input",p.case)
    return dict(slot=p.s["slot"],case=p.case,arm=p.s["arm"],claim=p.claim,controls=controls(p.case),
                sources=prices,steps=metrics,axioms=checks,evidence=info,
                cost=base.price(prices,metrics,hi-lo)),files


def receipt(job,pin,prepared,lo,hi,records,data):
    return encode(dict(schema=SCHEMA,review=pin,command=key(job),keys=job["keys"],setup=key(prepared),
                       startNs=lo,endNs=hi,records=records,observations=data,acceptance=False))+b"\n"


def produce(root,src,slots,commands,pin,prepared,index,invoke,clock=monotonic_ns):
    """Only the supervisor may supply invoke. Record all attempted stages even on a stop."""
    need(base.valid(pin) and type(index) is int and 0<=index<len(TRIALS),"binding")
    same(jobs(root,src,slots),commands,"owner table")
    job=commands[index]
    folder=root/job["output"]
    work,logs=folder/"work",folder/"logs"
    folder.mkdir(mode=0o700)
    lo=clock()
    records=[]
    pending=None
    try:
        base.setup(src,prepared)
        p=plan(src,slots[job["keys"][0]])
        base.isolated(p)
        logs.mkdir()
        for f,raw in p.inputs.items():
            base.put(work/f,raw)
        for link,dst in diag.links(folder,p).items():
            need(dst.resolve(strict=True)==dst,"indirect project")
            link.symlink_to(dst)
        for step in steps(folder,job,p):
            name=step["name"]
            if step["artifact"]:
                need(os.path.lexists(work/step["artifact"])==name.startswith("read-"),"prior product")
            start=clock()
            pending=dict(step=step,startNs=start)
            status=invoke(parse(encode(step)),logs/(name+".stdout"),logs/(name+".stderr"))
            raw=base.capture(folder,step,start,clock(),status)
            records.append(raw)
            pending=None
            same(status,0,"command "+name)
            if name in ("write-Program","read-Program"):
                diag.native(src,p,folder,step,raw,start,raw["endNs"])
        data,files=review(src,prepared,folder,job,p,records,lo,clock())
        diag.inventory(folder,p,files)
        base.validate_tools(prepared)
        hi=clock()
        data["cost"]=base.price(data["sources"],data["steps"],hi-lo)
        path=folder/"receipt.json"
        base.put(path,receipt(job,pin,prepared,lo,hi,records,data))
        return dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(direct(path).read_bytes()))
    except Exception as exc:
        base.put(folder/"failed.json",encode(dict(command=key(job),review=pin,setup=key(prepared),
            startNs=lo,endNs=clock(),steps=records,pending=pending,error=type(exc).__name__))+b"\n")
        raise


def summary(prepared,outputs):
    """Time and per-attempt input are additive. A second view counts identical locations only once."""
    distinct={}
    raw=costs=0
    seeds={}
    for (row,case,arm),data in zip(TRIALS,outputs,strict=True):
        same([data["case"],data["arm"]],[case,arm],"comparison grid")
        amounts=data["sources"]
        prices=data["cost"]
        elapsed=prices["chargedNs"]
        same(sum(x["elapsedNs"] for x in data["steps"].values())+prices["outsideStagesNs"],
             elapsed,"wall reconciliation")
        need(type(elapsed) is int and elapsed>0 and prices["outsideStagesNs"]>=0,"clock")
        costs+=elapsed
        primary=data["steps"]["terms"]["report"]["endpoint"]
        same(data["claim"],primary["name"],"root identity")
        # Open iterator and owner goals are syntactically the same across branches.
        if row=="combine":
            same(primary["type"],seeds.setdefault(case,primary["type"]),"open type shape")
        same(sum(u["tokens"] for u in amounts.values()),prices["tokens"],"input reconciliation")
        raw+=prices["tokens"]
        for u in amounts.values():
            same(distinct.setdefault((u["path"],u["sha256"]),u["tokens"]),u["tokens"],"site price")
    setup=prepared["elapsedNs"]
    return dict(schema=SCHEMA,observations=outputs,ownerNs=costs,setupNs=setup,setup=key(prepared),
                chargedNs=costs+setup,attemptTokens=raw,distinctTokens=sum(distinct.values()),
                acceptance=False)


def check(root,src,slots,commands,pin,prepared,stamps):
    """Read without launching. Recompute the observation from bound sources and raw artifacts."""
    need(base.valid(pin),"review pin")
    same(jobs(root,src,slots),commands,"owner table")
    base.setup(src,prepared)
    outputs=[]
    prior={}
    boundaries=[]
    for job,stamp in zip(commands,stamps,strict=True):
        s=slots[job["keys"][0]]
        p=plan(src,s)
        base.isolated(p)
        folder=root/job["output"]
        path=folder/"receipt.json"
        raw=direct(path).read_bytes()
        lo,hi=stamp["startNs"],stamp["endNs"]
        need(type(lo) is type(hi) is int and prior.get(s["row"],0)<=lo<hi,"row chronology")
        prior[s["row"]]=hi
        boundaries.append((lo,hi))
        same(stamp,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(raw)),"external stamp")
        records=parse(raw)["records"]
        data,files=review(src,prepared,folder,job,p,records,lo,hi)
        need(raw==receipt(job,pin,prepared,lo,hi,records,data),"altered receipt")
        diag.inventory(folder,p,files|{"receipt.json"})
        need(raw==direct(path).read_bytes(),"receipt drift")
        outputs.append(data)
    boundaries.sort()
    need(all(a[1]<=b[0] for a,b in zip(boundaries,boundaries[1:])),"overlapping comparisons")
    base.validate_tools(prepared)
    return summary(prepared,outputs)
