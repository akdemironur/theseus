"""Public single-pass controls. Only the approved supervisor may execute these jobs."""
from pathlib import Path
import re
import time

import b1_projection as b
from b1_projection import n, ROOT, BASE, cov, same, need, fields, key, replay, catalog, digest, intval
import b1_control_terms as t

POLICY="08d6a41c9c7b3fbab3d42b7d055839c122f9830628fb45a3031cb4975c1235bd"
CASES=["refs","search",*t.INTEGRALS,*t.GATES]
LIB="examples/library/"
TERMS=BASE+"b1_control_terms.py"
EXTRA="changes"
SOURCE_PINS={
    "Theseus/Applications/AdjustCode.lean":"9e7b5baa0726f18b66850776e408155fb2d615f9f7a32b0e3282fa945e1a9cf3",
    "Theseus/Applications/AdvanceCode.lean":"4b7d5a217af496455317317743545c0925d45db1d66e42d85177576323d97609",
    "Theseus/Applications/ConversionLink.lean":"c5df2f34d5b919465408a556560275e34e6fe637c132cc870cb05870c156dcb6",
    "Theseus/Applications/ConversionWitness.lean":"2f98b878800482ee29e1ba7603b9053f2cb174a2a78f11c51f7342114a66f150",
    "Theseus/Applications/Seek/ImplementationAt.lean":"b46791816801e39e8ceccc201e56112b1499920f156709eb836a574552243aeb",
    "Theseus/Applications/Seek/SelectedAt.lean":"b63399c15b843ac72a7e631432fded4a62087f66742020fa2e4be2169b8229ef",
    "Theseus/Applications/Slots/Body.lean":"cf8868895b92f89367b51dc5bbeacc1c0c146bb7b15be3f9dacd36bd5217fc15",
    "Theseus/Applications/Slots/Selected.lean":"631e6b61510e7f5186766438ecdc1c3e50a06f69ac245c86e04871ab82f5b81f",
    "examples/library/conversion.cpp":"9379624e15be07f63e23af9be02f47a13cda073326b7670ddca8f1efe6eda8fa",
    "examples/library/conversion.hpp":"45914877735aab0eef8d8b825dddd731c4162421d5d22767d3eaeee981b8b841",
    "examples/library/conversion_method.cpp":"8dfef3079f22e122e8ed2c1bc373373bc1ae0192f4930bc7b220f42990ac7ceb",
    "examples/library/conversion_method.hpp":"3fb34e7fb6f09fda21790d41f628c014bd76daf7f2c1e762a2d6fb539362fc8c",
    "examples/library/int_list.hpp":"8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca",
    "examples/library/mini_vector.hpp":"6bdb9700f7ca5760cf7d9afcd153eac5f727047cc94675fa39fa048997fac82b",
    "examples/library/ref_a.cpp":"d33f422a6196522d9840fc902122a2b187da5d50079fe55c988e989943c5cadb",
    "examples/library/ref_array.hpp":"46dd7e8906510383a40c25f6feebb8c399f064e3d9f22f1df89fbac9f28a865a",
    "examples/library/ref_array_instances.hpp":"65e6b5e07ced9622c9f55b1726ed80c217e446e8a93195ed09702ef12703a3a0",
    "examples/library/ref_b.cpp":"a3079ab7f0f50ec5bf876c4db5aa93c406cb5630ccadbc7ffc406a41a251be57",
    "examples/library/search.hpp":"fc0122b94574085537441ad12405606770140cd5bd938b85aa6c75b2f37f1116",
    "examples/library/search_cursor.cpp":"5ba8ea482019e27fbadfdf9d9a7b480d93cd952f9e3f41797aa445363816f7f0",
    "examples/library/search_pointer.cpp":"787bb5e598e8c24b9599e2a99a2251bd53691b69b048f67e6b6c16848d2acfbc",
    "examples/library/search_selection.cpp":"179ae30ac576ab9265e087d78daf449d621f78ad3dc6acbe946b3706aa8e3c38",
    "examples/library/unique_int.hpp":"80a5479fafddb0107247865809ce341c75d1fde2ca01c2974fd043de2b7c5323",
    "lean-toolchain":"8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "tests/framework/IntegralControls.lean":"2c42ed19368d6dfcd4bf2b6918e66e168b918e170c25bfab623158ac532c0595",
    "tests/framework/SearchBody.lean":"261b25ade979252287549f565d5abfa2575538838c62e555a4c0a95fc9709f55",
    "tests/framework/SearchClient.lean":"418b0cd184cb33eb916c0b759048c170ff15de2cf4d6da1adbb151b796d0eccd",
    "tests/framework/SearchInterface.lean":"78717a18ecb8a3bd9185c2e9d29fad574b38a6ea5710464de65582bfe955c59d",
    "tests/framework/Slots.lean":"086ce71dc67c4794319c02b4753f777e47a783db0274925dccffa7b532a0a0ad",
    "tests/framework/guarded_move.cpp":"aac391a2061ef47a009866d8830dca0718679165f38784eb8b4c37742bd9247c",
    "tests/framework/guarded_pop.cpp":"8ec2854763863577f5c234fdfc3ac1840f26b5895e6b1d2fbd10f3aa4528331f",
    "tests/framework/planner/GuardWitness.lean":"426fb36b4b0ff8cd4be3ed845d8027abecba0519ae88486d374cffbbf401601f",
    "tests/framework/search_guarded.cpp":"8fa5f8e4de1035684fc795d1ef7cba057eb1a9502ecc757ecb1687de24c75263",
    "verification/deterministic/panel/direct-v1.json":"1ff15aac6de8fd6f4553a1734cf3a3cf1862a7f14cdcf9f2c8a0508e7ab73394",
}
PRIMARY={
    "refs":["ref_array_instances.hpp","ref_array.hpp","mini_vector.hpp"],
    "search":["search.hpp","search_selection.cpp"]}
MUTATIONS={
    "refs":[("ChangedIndex","badIndex","ref_array.hpp","return data[i];","return data[0];"),
            ("ChangedCapacity","badCapacity","ref_array.hpp","return N;","return 0;")],
    "search":[("ChangedIncrement","badOperator","search.hpp","++pos;","--pos;")]}
FILES={
    "refs":[("CurrentReferences",t.REF+"library",""),("CurrentNumbers",t.REF+"numbers","ref_a.cpp"),
            ("CurrentObjects",t.REF+"objects","ref_b.cpp")],
    "search":[("CurrentSearch",t.SEEK+"library",""),("CurrentPointer",t.SEEK+"pointer","search_pointer.cpp"),
              ("CurrentCursor",t.SEEK+"cursor","search_cursor.cpp"),
              ("CurrentGuarded",t.SC+"guardedProgram","tests/framework/search_guarded.cpp")]}


def source(path):
    f=ROOT/path
    need(f.resolve()==f and f.is_file(),"nonliteral source "+path)
    raw=f.read_bytes()
    if path in SOURCE_PINS:
        same(cov.digest(raw),SOURCE_PINS[path],"reviewed source "+path)
    return raw.decode()


def unit(files,definition,flags):
    return dict(files=files,definition=t.BASE+definition,flags=flags)


def cpp(site):
    """Current programs and one isolated include tree for each rejected edit."""
    native,pairs,changes={},{},{}
    if site in t.GATES:
        stem,header=("move","unique_int") if site=="owner-gate" else ("pop","int_list")
        f=LIB+header+".hpp"
        native["ControlProgram"]=unit(["tests/framework/guarded_"+stem+".cpp",f],"program",
                                      ["--link",f,"--include",".","--declarations"])
    elif site in t.INTEGRALS:
        # Both headers and both clients occur in ConversionLink and ConversionWitness.
        for mod,name,stem in (("CurrentNext","increment","conversion"),
                              ("CurrentAdjust","adjustment","conversion_method")):
            f=LIB+stem+".hpp"
            native[mod]=unit([f],mod,["--library","--declarations"])
            native[mod+"Main"]=unit([LIB+stem+".cpp",f],mod+"Main",["--link",f])
            pairs.update({mod:t.INTEG+name,mod+"Main":t.INTEG+name+"Program"})
    else:
        def library(mod,definition,prefix,client=""):
            files=[prefix+src for src in PRIMARY[site]]
            flags=["--include",prefix.rstrip("/")]
            if site=="search":
                flags+=["--instantiate",files[1]]
            if client:
                linked=client if "/" in client else LIB+client
                spec=unit([linked,*files],definition,["--link",files[0],*flags])
            else:
                spec=unit(files,definition,["--library",*flags,"--declarations"])
            native[mod]=spec
        for mod,target,client in FILES[site]:
            library(mod,mod,LIB,client)
            pairs[mod]=target
        for mod,name,changed,old,new in MUTATIONS[site]:
            prefix=mod+"/"+LIB
            for path in PRIMARY[site]:
                raw=source(LIB+path)
                if path==changed:
                    same(raw.count(old),1,"unique mutation "+mod)
                    raw=raw.replace(old,new)
                changes[prefix+path]=raw
            library(mod,name,prefix)
    for mod,record in native.items():
        for path in record["files"]:
            if path not in changes:
                source(path)
    return native,pairs,changes


def imports(raw):
    observed=re.findall(r"^import ("+catalog.NAME+r")[ \t]*$",raw,re.M)
    same(len(observed),len(re.findall(r"^(?:public |meta )?import\b",raw,re.M)),"literal imports")
    same(len(observed),len(set(observed)),"unique imports")
    return observed


def literal_graph(site,texts,native):
    """Rebuild operation modules, original tracked imports, tests and all their consumers."""
    graph={}
    needed={"tests.framework.KernelDeps","tests.framework.AuditParts","tests.framework.AuditModules"}
    if site in t.GATES:
        needed.update([t.AUTO+"Gate",t.AUTO+"Mode",
                       t.LB+("Unique" if site=="owner-gate" else "IntList")+".Library"])
    if site in t.INTEGRALS:
        needed.update(t.full(t.FW,"Integral IntegralRead IntegralMode"))
    if site=="refs":
        needed.update([t.REF+k for k in ("Library","Numbers","Objects","Algorithm","Implementation")])
    if site=="search":
        needed.update([t.SEEK+k for k in ("Library","Pointer","Cursor")])
    active=set()
    def visit(name):
        if name in graph or name.partition(".")[0] in catalog.EXTERNAL or name in texts:
            return
        need(name not in active,"cycle "+name)
        active.add(name)
        if name in native:
            deps=["Theseus.Declarations" if "--declarations" in native[name]["flags"] else "Theseus.Syntax"]
            path,base=name+".lean","@translations"
        else:
            need(name.startswith(("Theseus.","tests.framework.")),"unbound module "+name)
            path,base=name.replace(".","/")+".lean","."
            deps=imports(source(path))
        for child in deps:
            need(child not in texts,"import of generated proof "+child)
            visit(child)
        own=(name in native or name in needed or name.startswith((t.AP,t.INTEG,"tests.framework.")))
        compile_here=own or any(graph.get(ch,{}).get("compile",False) for ch in deps)
        graph[name]=dict(path=path,base=base,compile=compile_here,imports=deps)
        active.remove(name)
    for raw in texts.values():
        for name in imports(raw):
            visit(name)
    same(sorted(set(native)&set(graph)),sorted(native),"all native inputs consumed")
    need(needed<=set(graph),"unreached required graph "+str(sorted(needed-set(graph))))
    return graph


def scope(site,case):
    graph=case["graph"]
    def cut(name,must,absent):
        reached=n.phases.closure(graph,name)
        need(set(must)<=reached,"missing dependency of "+name+" "+str(sorted(set(must)-reached)))
        need(not set(absent)&reached,"crossed cut "+name+" "+str(sorted(set(absent)&reached)))
    cut(t.INPUT,[],[t.AUDIT,t.LINK,t.TEST,*[x[0] for x in MUTATIONS.get(site,[])]])
    if site in t.GATES:
        move=site=="owner-gate"
        op=t.AP+("OwnerRegistration" if move else "ChainCallerRegister")
        provider=t.AP+("Owner" if move else "ChainAPI")
        cut(t.INPUT,[op,"ControlProgram",t.AUTO+"Gate"],
            [provider,"ControlWitness",t.LB+("Unique" if move else "IntList")+".Library"])
        cut("ControlWitness",["ControlProgram"],[t.INPUT,t.LINK,op,provider])
        cut(t.LINK,[provider,t.INPUT],["ControlWitness"])
    elif site=="refs":
        cut(t.INPUT,[t.SLOTS+"Selected",t.REF+"Numbers",t.REF+"Objects"],[t.REF+x for x in
            ("Implementation","Methods","Algorithm","Translation","Client")])
        cut(t.SLOTS+"Body",[t.REF+"Layout"],[t.REF+"Library"])
    elif site=="search":
        cut(t.INPUT,[t.DYN+"ImplementationAt",t.SC+"Public"],[t.AP+"SeekResults",t.AP+"SeekLink",
            t.DYN+"Implementation",t.DYN+"Selected",t.SEEK+"Implementation"])
        cut(t.SC+"Public",[t.AP+"SeekGuarded"],[t.DYN+"ImplementationAt",t.SEEK+"Library",t.DYN+"Body"])
    else:
        for name in ("AdvanceCode","AdjustCode"):
            other="AdvanceCode" if name=="AdjustCode" else "AdjustCode"
            cut(t.AP+name,[t.FW+"IntegralMode"],[t.AP+other,t.AP+"ConversionLink",t.AP+"ConversionWitness"])
        cut(t.AP+"ConversionWitness",[t.INTEG+"IncrementProgram",t.INTEG+"AdjustmentProgram"],
            [t.AP+"ConversionLink",t.FW+"IntegralMode"])
    if site in MUTATIONS:
        cut(t.TEST,[m for m,*_ in MUTATIONS[site]],[t.LINK])
    for name in graph:
        if name.startswith(("tests.framework.",t.AP)):
            need(graph[name]["compile"],"cached proof "+name)


def design(folder,site):
    native,pairs,changes=cpp(site)
    texts=t.modules(site,source(t.WITNESS) if site in t.GATES else "")
    texts[t.AUDIT]=t.audit(site,texts,pairs)
    graph=literal_graph(site,texts,native)
    case=b.graph(folder,texts,(graph,native),t.AUDIT)
    scope(site,case)
    return texts,case


def surface(site,lines):
    names=t.law(site)+t.operation(site)+[v for ns in t.controls(site).values() for v in ns]
    stamp="checked preservation "+site
    same(lines.count(stamp),1,"one preservation check")
    reports=[]
    for line in lines:
        if line==stamp:
            continue
        if re.fullmatch(r"proof occurrence .+ in (ControlInput|ControlNegative) also resolves in \S+",line):
            continue
        hit=re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
        need(hit,"unexpected preservation audit output")
        axs=hit[2].split(", ") if hit[2] else []
        need(set(axs)<={"propext","Quot.sound","Classical.choice"} and len(axs)==len(set(axs)),
             "unapproved assumptions")
        reports.append((hit[1],axs))
    same([v[0] for v in reports],names,"missing role or control")
    return reports


class Controls(b.Adapter):
    ROW,SELF="controls",BASE+"b1_controls.py"
    SITES,ARMS,POLICY=CASES,["preserve"],POLICY
    MEASURED,AUDIT=t.INPUT,t.AUDIT

    def endpoints(self,slot):
        site=slot["case"]
        return dict(law=t.law(site),operation=t.operation(site))

    def controls(self,slot):
        return t.controls(slot["case"])

    def base_slots(self,matrix):
        row,=[r for r in matrix["rows"] if r["id"]==self.ROW]
        same(key(row),POLICY,"controls row")
        jobs={}
        for s in cov.slots(dict(matrix,rows=[row]),[]):
            same([s[k] for k in "trial protocol output lane input cohort condition".split()],
                 [1,"single","first","independent","legacy","public",None],"control policy")
            same(s["controls"],list(self.controls(s)),"control order")
            same(s["replay"],list(self.endpoints(s)),"roles")
            target=matrix["cases"][s["case"]]
            names=t.law(s["case"])+t.operation(s["case"])
            need(set(target.get("preserve",[]))<=set(names),"preserved theorem set")
            jobs["slot/"+s["slot"]]=s
        self.roster(list(jobs.values()))
        return jobs

    def design(self,folder,slot,deps):
        return design(folder,slot["case"])

    def inputs(self,case,slot,texts):
        site=slot["case"]
        files={TERMS,BASE+'panel/direct-v1.json','lean-toolchain'}
        for path in files-{TERMS}:
            source(path)
        if site in t.GATES:
            files.add(t.WITNESS)
        for mod,spec in case["graph"].items():
            if mod in texts or mod in case["native"]:
                continue
            raw=source(spec["path"])
            if "-- Generated by theseus import" not in raw:
                continue
            rows=re.findall(r"^-- (\S+) SHA256 ([0-9a-f]{64})$",raw,re.M)
            stamps=[(p,v) for p,v in rows if p!="Declarations"]
            need(stamps,"missing native identity "+mod)
            for p,sha in stamps:
                need(not Path(p).is_absolute() and ".." not in Path(p).parts,"nonlocal embedded source")
                same(cov.digest(source(p).encode()),sha,"unbound native source "+p)
                files.add(p)
        return files

    def recipe(self,folder,slot,deps):
        texts,case,files=super().recipe(folder,slot,deps)
        virtual=cpp(slot["case"])[2]
        need(virtual.keys()<=set(files),"missing virtual inputs")
        for path in virtual:
            need(not (ROOT/path).exists(),"shadowed mutation path "+path)
        return texts,case,sorted(set(files)-set(virtual))

    def command(self,root,src,slot,system):
        job=super().command(root,src,slot,system)
        job["lane"]="independent"
        job["policy"]=key([dict(policy=key(slot),lane="independent",revision=src["commit"])])
        return job

    def proposals(self,root,src,slots,routes,matrix,system):
        base=self.base_slots(matrix)
        subset={k:s for k,s in slots.items() if s["row"]=="controls"}
        same(list(subset),list(base),"control order")
        same(subset,base,"control slots")
        jobs={}
        for k,s in base.items():
            job=self.command(root,src,s,system)
            if routes is not None:
                r=routes[k]
                same([r[f] for f in ("command","output","ordinal")],
                     [key(job),job["output"],0],"independent control route")
                wave=intval(r["wave"],1)
                need(wave<intval(routes["checkpoint-2"]["wave"],1),
                     "outside checkpoint window")
            jobs[k]=job
        return jobs,{}

    def location(self,root,src):
        super().location(root,src)
        same(str(Path(t.__file__).resolve()),str(ROOT/TERMS),"term templates")
        same(src["files"][TERMS]["sha256"],digest(ROOT/TERMS),"term revision")

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"stage ordering")
        need(all(not logs[m].strip() for m in texts if m!=self.AUDIT),"unplanned projected output")
        site=slot["case"]
        audit=logs[t.AUDIT].splitlines()
        roles=surface(site,audit)
        return dict(roles=roles,checks=audit,nativeIdentities=cpp(site)[1],
                    dependencyChecks=list(t.checks(site)),stageOrder=case["order"])

    def prices(self,case,slot,texts,raw):
        result=b.partition(case,texts,t.INPUT,raw)
        result["scope"]="Single control identity only. Shared and original sources counted once in this slot."
        return result


    def steps(self,folder,ctx):
        # Only the two CLI operations per rejected translation run in the isolated tree.
        bad={m for entries in MUTATIONS.values() for m,*_ in entries}
        for step in super().steps(folder,ctx):
            op,_,mod=step["name"].partition("-")
            if op in ("write","read") and mod in bad:
                step=dict(step,cwd=str(folder/EXTRA))
            yield step

    def produce(self,root,src,slot,job,pin,invoke,clock=time.monotonic_ns):
        created=False
        def forward(step,stream):
            nonlocal created
            if step["cwd"]!=str(ROOT):
                folder=root/job["output"]
                same(step["cwd"],str(folder/EXTRA),"mutation cwd")
                overlay(folder,slot["case"],write=not created)
                created=True
            return invoke(step,stream)
        return super().produce(root,src,slot,job,pin,forward,clock)

    def record(self,folder,ctx,texts,slot,job,pin,start,end,events):
        # The normal trial reader requires the exact (possibly changed) native input
        # digest map. Keep that separate from the reviewed project source inventory.
        site=slot["case"]
        if site not in MUTATIONS:
            return super().record(folder,ctx,texts,slot,job,pin,start,end,events)
        need(type(pin) is str and re.fullmatch("[a-f0-9]{64}",pin),"review pin")
        need(intval(start,1)<intval(end,1) and type(events) is list,"job clock")
        for m,text in texts.items():
            need((folder/(m+".lean")).read_bytes()==text.encode(),"generated input drift")
        staged=overlay(folder,site)
        need(set(staged).isdisjoint(ctx["files"]),"overlay replaces approved inputs")
        joined={**ctx["files"],**staged}
        trial=folder/"trial"
        rows,prior,logs=[],start,{}
        for step,ev in zip(self.steps(folder,ctx),events,strict=True):
            tag,output=step["name"],step["output"]
            log=b.stage_file(folder,tag,"log")
            actual=digest(Path(output)) if output else None
            saved=b.stage_row(step,log,ev,prior,end,actual)
            same(replay.read(b.stage_file(folder,tag,"json")),saved,"child receipt "+tag)
            if tag=="compile-"+self.MEASURED:
                same([step["argv"],step["env"]],[job["argv"],job["env"]],"anchor")
            if tag.startswith("compile-"):
                logs[tag[8:]]=log.read_text()
            if tag=="fresh-input":
                same(log.read_text().splitlines(),["replaying "+self.MEASURED+" with --fresh"],"fresh application")
            rows.append((tag,ev))
            prior=ev["endNs"]
        case=ctx["case"]
        inspected=replay.verify(trial,case,dict(ctx,files=joined))
        same(inspected["checked"],case["order"],"kernel scope")
        same(inspected["fresh"],self.LIMITS["fresh"],"fresh replay policy")
        observed=self.reports(case,slot,texts,logs)
        manifest={}
        for p in sorted(folder.rglob("*")):
            need(not p.is_symlink(),"indirect artifact")
            if p==folder/"receipt.json" or p.is_dir():
                continue
            need(p.is_file() and p.stat().st_nlink==1,"aliased artifact")
            manifest[str(p.relative_to(folder))]=digest(p)
        ep=self.endpoints(slot)
        same(list(ep),slot["replay"],"ordered proof roles")
        raw=n.costs(ctx,folder,texts)
        raw["wholeFiles"].update({k:n.lex(text,Path(k).suffix) for k,text in cpp(site)[2].items()})
        prices=self.prices(case,slot,texts,raw)
        same(staged,overlay(folder,site),"unstable control sources")
        return dict(schema="theseus.b1-controls/1",scope="controls-projection",review=pin,
                    command=key(job),slot=slot,controls=self.controls(slot),projections=ctx["generated"],
                    context=key(ctx),sealed=manifest,inspected=key(inspected),startNs=start,endNs=end,
                    events=events,elapsed=self.summarize(case,rows,start,end),prices=prices,endpoints=ep,
                    observed=observed,missingRoles=[],overlays=staged,
                    stageContexts={step["name"]:step["cwd"] for step in self.steps(folder,ctx)})

    def check(self,root,src,slot,job,pin,before):
        if slot["case"] not in MUTATIONS:
            return super().check(root,src,slot,job,pin,before)
        folder,texts,ctx=self.setup(root,src,slot,job)
        fields(before,"command startNs endNs exit sha256")
        same([before["command"],before["exit"]],[key(job),0],"control stamp")
        extra=["fresh-input.log","fresh-input.json"] if self.LIMITS["fresh"] else []
        same(sorted(p.name for p in folder.iterdir()),
             sorted(["trial",EXTRA,"receipt.json",*extra,*(m+".lean" for m in texts)]),"control inventory")
        path=folder/"receipt.json"
        need(folder.resolve()==folder and path.stat().st_nlink==1,"indirect control")
        data=cov.read(path,before["sha256"])
        summary=self.record(folder,ctx,texts,slot,job,pin,before["startNs"],before["endNs"],data["events"])
        same(data,summary,"control receipt")
        same(self.setup(root,src,slot,job)[2],ctx,"unstable inputs")
        same(digest(path),before["sha256"],"unstable receipt")
        return dict(status=self.ROW+"-projection",acceptance=False,newBodyCredits=0,observation=before["sha256"],
                    **{k:summary[k] for k in ("slot","elapsed","prices","endpoints","observed","controls",
                                              "projections","missingRoles","overlays","stageContexts")})


def overlay(folder,site,write=False):
    need(site in MUTATIONS,"unexpected C++ delta")
    work=folder/EXTRA
    need(work.resolve()==work,"indirect control directory")
    payload=cpp(site)[2]
    expected={**payload,"lean-toolchain":source("lean-toolchain")}
    if write:
        work.mkdir(mode=0o700)
        for rel,text in expected.items():
            f=work/rel
            need(f.resolve()==f and f.is_relative_to(work),"mutation escaped")
            f.parent.mkdir(parents=True,exist_ok=True)
            with f.open("xb") as out:
                out.write(text.encode())
    replay.exact_dir(work,expected)
    for path,text in expected.items():
        f=work/path
        need(f.stat().st_nlink==1 and f.read_bytes()==text.encode(),"changed mutation "+path)
    return {p:cov.digest(v.encode()) for p,v in payload.items()}


assign=Controls()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check


def checkpoint_requirements(matrix):
    """Supplementary obligations outside these six independent slot receipts."""
    import json
    same(matrix["schedule"]["checkpoints"],[2,4,7,11],"checkpoint policy")
    groups=json.loads(source(BASE+"panel/direct-v1.json"))["companions"]
    roots=[("" if group in ("counted callback","cursor and drain") else t.AP)+name
           for group,names in groups.items() for name in names]
    need(len(groups)==7 and len(set(roots))==len(roots)==36,"supplemental roots")
    return {"checkpoint-"+str(k):roots.copy() for k in matrix["schedule"]["checkpoints"]}


def require_companions(matrix,authenticated):
    """Check coverage only. A separate owner must first authenticate the observations.

    The trusted caller supplies one ordered root vector from each verified checkpoint.
    This comparison cannot authenticate executions, their content, times or revision.
    """
    obligation=checkpoint_requirements(matrix)
    same(list(authenticated),list(obligation),"checkpoint order")
    same(authenticated,obligation,"supplemental roots at each checkpoint")
