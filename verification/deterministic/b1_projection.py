"""Mechanism comparisons with one positive compilation anchor per serial slot.

The trusted installed subclass supplies only reviewed recipes and data readers.
No dynamic imports, source paths or callbacks come from a submitted plan.
"""
from pathlib import Path
import json
import os
import re
import sys
import time

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE+"b1_projection.py"
sys.path.insert(0, str(ROOT/BASE))
import b1_infer as n
import b1_linked_infer as j
import b1_links as links
from b1_infer import cov, need, same, fields, key, digest, stage_row, stage_file, replay, intval, catalog


def support(*names):
    """Merge registered literal import graphs, without invoking the jobs."""
    graph, native = {}, {}
    for name in names:
        with n.phases.register(name) as case:
            for dest, field in ((graph,"graph"),(native,"native")):
                for mod,row in case[field].items():
                    same(dest.setdefault(mod,row),row,"ambiguous support "+mod)
    return graph, native


def graph(folder, texts, deps, root):
    """Add flat, new module names and keep only literal transitive imports."""
    nodes, native = deps
    nodes = nodes.copy()
    for m,text in texts.items():
        need(m not in nodes and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",m),"flat module collision")
        deps = re.findall(r"^import (\S+)$",text,re.M)
        need(len(deps)==len(set(deps))==len(re.findall(r"^import\b",text,re.M)), "nonliteral header")
        nodes[m] = dict(base=str(folder),path=str(folder/(m+".lean")),compile=True,imports=deps)
    return links.restrict(root,nodes,native)


def original_inputs(case,texts):
    return set(links.inputs(case))-{case["graph"][m]["path"] for m in texts}


class Adapter:
    """Override the constants and six hooks below, plus optional support()."""
    ROW: str
    INPUT_MODE = "domain-assisted"
    POLICY: str
    SELF: str
    SITES: list
    ARMS: list
    MEASURED: str
    AUDIT: str
    LIMITS = n.CAP.copy()
    COHORT = "public"
    EXTRA = ()

    def material(self, folder, ctx, create):
        """An optional adapter reconstructs its own per-module input digests from reviewed files."""
        return {}

    def support(self):
        return None

    def design(self, folder, slot, deps):
        raise NotImplementedError

    def endpoints(self, slot):
        raise NotImplementedError

    def controls(self, slot):
        raise NotImplementedError

    def inputs(self, case, slot, texts):
        raise NotImplementedError

    def reports(self, case, slot, texts, logs):
        raise NotImplementedError

    def prices(self, case, slot, texts, raw):
        raise NotImplementedError

    def roster(self, slots):
        same([(s["case"],s["arm"]) for s in slots],[(s,a) for s in self.SITES for a in self.ARMS],
             self.ROW+" roster")

    def base_slots(self, matrix):
        row, = [r for r in matrix["rows"] if r["id"]==self.ROW]
        same(key(row),self.POLICY,self.ROW+" policy")
        result = {}
        for s in cov.slots(dict(matrix,rows=[row]),[]):
            same([s[k] for k in "trial protocol output lane input cohort condition".split()],
                 [1,"compare","first","serial",self.INPUT_MODE,self.COHORT,None],"base comparison")
            same(s["controls"],list(self.controls(s)),"controls")
            same(s["replay"],list(self.endpoints(s)),"proof roles")
            result["slot/"+s["slot"]] = s
        self.roster(list(result.values()))
        return result

    def recipe(self, folder, slot, deps):
        texts, case = self.design(folder,slot,deps)
        same(case["root"],self.AUDIT,"audit module")
        same([m for m in case["order"] if m in texts], list(texts), "projection stages")
        need(self.MEASURED in texts and self.AUDIT in texts and self.AUDIT!=self.MEASURED,"projected roots")
        for m in texts:
            f = folder/(m+".lean")
            spec = case["graph"][m]
            same([spec["base"],spec["path"],spec["compile"]],[str(folder),str(f),True],"projected module "+m)
        files = set(self.inputs(case,slot,texts)) | original_inputs(case,texts)
        files.update([SELF,self.SELF,n.SELF,j.SELF,BASE+"b1_order.py",BASE+"b1_coverage.py",
                      "scripts/framework_measure.py"])
        return texts, case, sorted(files)

    def sources(self, slots):
        self.roster(slots)
        files, deps = set(), self.support()
        for slot in slots:
            files.update(self.recipe(ROOT,slot,deps)[2])
        return sorted(files)

    def location(self, root, src):
        j.location(root,src)
        for module,rel in [(__name__,SELF),(type(self).__module__,self.SELF)]:
            same(str(Path(sys.modules[module].__file__).resolve()),str(ROOT/rel),"projection reader")
            same(src["files"][rel]["sha256"],digest(ROOT/rel),"controller revision")

    def command(self, root, src, slot, system):
        out = self.ROW+"-"+slot["slot"]
        folder = root/out
        work = folder/"trial/objects"
        spec = dict(policy=key(slot),lane="serial",revision=src["commit"])
        argv = [system["tools"]["lean"]["path"],"-j1","-R",str(folder),"-o",
                str(work/(self.MEASURED+".olean")),str(folder/(self.MEASURED+".lean"))]
        return dict(keys=["slot/"+slot["slot"]],output=out,revision=src["commit"],
                    policy=key([spec]),lane="serial",condition=None,argv=argv,env=replay.env(work,system))

    def bind(self, root, src, slot):
        self.location(root,src)
        same(slot,self.base_slots(cov.policies()[1])["slot/"+slot["slot"]],"unapproved slot")
        return self.command(root,src,slot,n.environment())

    def proposals(self, root, src, slots, routes, matrix, system):
        base = self.base_slots(matrix)
        subset = {k:s for k,s in slots.items() if s["row"]==self.ROW}
        same([k for k,s in subset.items() if s["protocol"]=="compare"],list(base),"projection order")
        jobs, missing, wave = {}, {}, 0
        for k,s in subset.items():
            if s["protocol"]!="compare":
                missing[k] = "no "+self.ROW+" promotion recipe"
                continue
            same(s,base[k],"base slot")
            job = self.command(root,src,s,system)
            if routes is not None:
                route = routes[k]
                same([route[f] for f in ("command","output","ordinal")],
                     [key(job),job["output"],0],"approved comparison")
                need(wave < intval(route["wave"],1),"serial comparison order")
                wave = route["wave"]
            jobs[k] = job
        return jobs, missing

    def project(self, root, src, slots, routes=None):
        self.location(root,src)
        return self.proposals(root,src,slots,routes,cov.policies()[1],n.environment())

    def approved(self, release, snapshot, plan, review, pin, root):
        routes = dict(cov.check(release,snapshot,plan,review,pin)["final"])
        lock = cov.read(review,pin)
        src = cov.read(snapshot,lock["snapshot"])["source"]
        _, matrix, panel = cov.policies()
        slots, _ = cov.inventory(matrix,panel,lock["decisions"])
        return src,*self.project(root,src,slots,routes)

    def steps(self, folder, ctx):
        trial = folder/"trial"
        system, case, fresh = ctx["system"],ctx["case"],ctx["limits"]["fresh"]
        env = replay.env(trial/"objects",system)
        for tag, argv, output in replay.commands(trial,case,system,fresh):
            yield dict(name=tag,argv=argv,env=env,cwd=str(ROOT),output=output)
        if fresh:
            argv = [system["tools"]["checker"]["path"],"--fresh","-v",self.MEASURED]
            yield dict(name="fresh-input",argv=argv,env=env,cwd=str(ROOT),output=None)

    def summarize(self, case, rows, start, end):
        stages, builds = {}, {}
        before = True
        for tag,ev in rows:
            if tag.startswith("compile-"):
                m = tag[8:]
                builds[m] = dict(ev,wallNs=ev["endNs"]-ev["startNs"])
                bucket = "prerequisite" if before else "controlSupport"
                if m==self.MEASURED:
                    bucket, before = "application", False
                elif m==self.AUDIT:
                    bucket = "audit"
            elif tag.startswith(("read-","write-")):
                bucket = "translation"
            else:
                bucket = "replay" if tag in ("fresh","fresh-input","replay") else "inspection"
            cur = stages.setdefault(bucket,dict(commands=0,wallNs=0,userUs=0,systemUs=0,peakKiB=0))
            cur["commands"] += 1
            cur["wallNs"] += ev["endNs"]-ev["startNs"]
            for f in ("userUs","systemUs"):
                cur[f] += ev[f]
            cur["peakKiB"] = max(cur["peakKiB"],ev["peakKiB"])
        same(list(builds),case["order"],"imported proof times")
        same(stages["replay"]["commands"],3 if self.LIMITS["fresh"] else 1,"kernel coverage")
        other = end-start-sum(x["wallNs"] for x in stages.values())
        need(other>=0 and stages["application"]["commands"]==stages["audit"]["commands"]==1,"unaccounted time")
        return dict(stages=stages,builds=builds,durationNs=end-start,otherNs=other)

    def setup(self, root, src, slot, job):
        """Rebuild and pin the selected case at both ends of the observation."""
        same(job, self.bind(root, src, slot), "approved comparison job")
        folder = root/job["output"]
        texts, case, paths = self.recipe(folder,slot,self.support())
        files = {}
        for f in paths:
            p = ROOT/f
            need(p.resolve() == p and p.is_relative_to(ROOT), "indirect source " + f)
            files[f] = digest(p)
            same(files[f], src["files"][f]["sha256"], "snapshot source " + f)
        system = n.environment()
        for tool in system["tools"].values():
            tool["sha256"] = digest(Path(tool["path"]).resolve(strict=True))
        for path in system["roots"]:
            base = Path(path)
            need(base.is_dir() and not any(os.path.lexists(base/catalog.obj(m)) for m in case["graph"]),
                 "external module shadowing")
        pins = replay.support_pins(dict(cases={self.ROW:case}))
        generated = {m:cov.digest(text.encode()) for m,text in texts.items()}
        return folder, texts, dict(case=case, files=files, generated=generated, limits=self.LIMITS.copy(),
                                   system=system, pins=pins)


    def record(self, folder, ctx, texts, slot, job, pin, start, end, events):
        """Reconstruct from live files. Never use a retained plan as the recipe."""
        need(type(pin) is str and re.fullmatch("[a-f0-9]{64}", pin), "review pin")
        need(intval(start, 1) < intval(end, 1) and type(events) is list, "job clock")
        for m,text in texts.items():
            need((folder/(m+".lean")).read_bytes() == text.encode(), "generated input drift")
        trial = folder/"trial"
        rows, prior, logs = [], start, {}
        for step, ev in zip(self.steps(folder, ctx), events, strict=True):
            tag, output = step["name"], step["output"]
            log = stage_file(folder, tag, "log")
            actual = digest(Path(output)) if output else None
            saved = stage_row(step, log, ev, prior, end, actual)
            if step["cwd"] != str(ROOT):
                saved["cwd"] = step["cwd"]
            same(replay.read(stage_file(folder,tag,"json")), saved, "child receipt " + tag)
            if tag == "compile-" + self.MEASURED:
                same([step["argv"],step["env"]], [job["argv"],job["env"]], "anchor")
            if tag.startswith("compile-"):
                logs[tag[8:]] = log.read_text()
            if tag == "fresh-input":
                same(log.read_text().splitlines(), ["replaying "+self.MEASURED+" with --fresh"], "fresh application")
            rows.append((tag,ev))
            prior = ev["endNs"]
        origins = self.material(folder,ctx,False)
        inspected = (replay.verify(trial, ctx["case"], ctx, native_origins=origins)
                     if origins else replay.verify(trial, ctx["case"], ctx))
        same(inspected["checked"], ctx["case"]["order"], "kernel scope")
        same(inspected["fresh"],self.LIMITS["fresh"],"fresh replay policy")
        same(list(logs),ctx["case"]["order"],"incomplete module reports")
        observed = self.reports(ctx["case"],slot,texts,logs)
        # Seal the whole retained tree as well as command receipts, including generated source.
        manifest = {}
        for p in sorted(folder.rglob("*")):
            need(not p.is_symlink(), "indirect artifact")
            if p == folder/"receipt.json" or p.is_dir():
                continue
            need(p.is_file() and p.stat().st_nlink == 1, "aliased or special artifact")
            manifest[str(p.relative_to(folder))] = digest(p)
        ep = self.endpoints(slot)
        same(list(ep), slot["replay"], "ordered proof roles")
        prices = self.prices(ctx["case"],slot,texts,n.costs(ctx,folder,texts))
        return dict(schema="theseus.b1-"+self.ROW+"/1", scope=self.ROW+"-projection", review=pin, command=key(job), slot=slot,
                    controls=self.controls(slot), projections=ctx["generated"],
                    context=key(ctx), sealed=manifest, inspected=key(inspected), startNs=start, endNs=end, events=events,
                    elapsed=self.summarize(ctx["case"],rows,start,end), prices=prices, endpoints=ep, observed=observed, missingRoles=[])


    def produce(self, root, src, slot, job, pin, invoke, clock=time.monotonic_ns):
        """Call invoke(step, merged_binary_stream) once per stage. Retain every attempted folder."""
        start = clock()
        folder, texts, ctx = self.setup(root, src, slot, job)
        folder.mkdir(mode=0o700)
        trial = folder/"trial"
        trial.mkdir()
        (trial/"objects").mkdir()
        (trial/"translations").mkdir()
        events, pending = [], "preparation"
        try:
            for m,text in texts.items():
                with (folder/(m+".lean")).open("xb") as out:
                    out.write(text.encode())
            self.material(folder,ctx,True)
            replay.stage(trial/"objects", ctx["case"], ctx["pins"])
            replay.publish(trial/"environment.json", replay.env(trial/"objects",ctx["system"]))
            for step in self.steps(folder,ctx):
                tag, output = step["name"], step["output"]
                pending = tag
                log = stage_file(folder, tag, "log")
                before = None
                if output and tag.startswith("read-"):
                    before = digest(Path(output))
                elif output:
                    need(not os.path.lexists(output), "preexisting result " + tag)
                with log.open("xb") as out:
                    left = clock()
                    result = invoke(dict(json.loads(json.dumps(step)), limits=self.LIMITS.copy()), out)
                    right = clock()
                events.append(dict(result, startNs=left, endNs=right))
                after = digest(Path(output)) if output else None
                if before:
                    same(before, after, "native read-back")
                row = stage_row(step, log, events[-1], start if len(events)==1 else events[-2]["endNs"], right, after)
                if step["cwd"] != str(ROOT):
                    row["cwd"] = step["cwd"]
                replay.publish(stage_file(folder,tag,"json"), row)
                if tag == "support":
                    replay.verify_support(log.read_text().splitlines(),ctx["case"],trial,ctx["pins"])
            pending = "inspection"
            end = clock()
            data = self.record(folder,ctx,texts,slot,job,pin,start,end,events)
            same(self.setup(root,src,slot,job)[2], ctx, "inputs changed during operation")
            replay.publish(folder/"receipt.json", data)
        except BaseException as error:
            replay.publish(folder/"failed.json", dict(pending=pending, error=type(error).__name__,
                                                      startNs=start, endNs=clock(), events=events))
            raise
        return dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=digest(folder/"receipt.json"))


    def check(self, root, src, slot, job, pin, before):
        """The supervisor authenticates the stamp independently, including the job's interval."""
        folder, texts, ctx = self.setup(root, src, slot, job)
        fields(before, "command startNs endNs exit sha256")
        same([before["command"], before["exit"]], [key(job),0], "slot stamp")
        extra = ["fresh-input.log","fresh-input.json"] if self.LIMITS["fresh"] else []
        same(sorted(p.name for p in folder.iterdir()),
             sorted(["trial","receipt.json",*self.EXTRA,*extra,*(m+".lean" for m in texts)]),
             "unexpected files")
        path = folder/"receipt.json"
        need(folder.resolve() == folder and path.stat().st_nlink == 1, "indirect or aliased job")
        data = cov.read(path,before["sha256"])
        summary = self.record(folder,ctx,texts,slot,job,pin,before["startNs"],before["endNs"],data["events"])
        same(data,summary,"comparison receipt")
        same(self.setup(root,src,slot,job)[2],ctx,"inputs changed while reading")
        same(digest(path),before["sha256"],"unstable receipt")
        return dict(status=self.ROW+"-projection", acceptance=False, newBodyCredits=0, observation=before["sha256"],
                    **{f:summary[f] for f in ("slot","elapsed","prices","endpoints","observed",
                                              "controls","projections","missingRoles")})


def partition(case, texts, measured, raw, references=(), sources=()):
    """Whole-file tokens, once per observed slot, including inspected inputs.

    Keep prebuilt support, rebuilt dependencies, projected modules, tracked C++
    inputs and unused references distinct. Dynamically generated module costs
    are additional work even when they overlap the text of the template.
    """
    prices = {}
    same(sorted(raw["generated"]),sorted(texts),"projection charges")
    same(sorted(raw["translated"]),sorted(case["native"]),"translation charges")
    rows = case["graph"]
    visible = set(links.restrict(measured,rows,case["native"])["graph"])
    paths = {}
    for m,spec in rows.items():
        if m in case["native"] or m in texts:
            continue
        path = spec["path"]
        need(path not in paths,"multiple module owners for source")
        role = "prerequisite" if m in visible else "controlSupport"
        paths[path] = role if spec["compile"] else "prebuilt"
    native = set(sources) | {f for unit in case["native"].values() for f in unit["files"]}
    need((paths.keys()|native) <= raw["wholeFiles"].keys(),"unpriced source dependency")
    for f,t in raw["wholeFiles"].items():
        role = paths.get(f,"nativeSource" if f in native else "archive" if f in references else "tooling")
        prices.setdefault(role,{})[f] = intval(t)
    for m,t in raw["generated"].items():
        same(t,n.lex(texts[m],".lean"),"projected source price "+m)
        role = "application" if m==measured else "projectedSupport" if m in visible else "projectedReview"
        prices.setdefault(role,{})[m+".lean"] = t
    prices["translation"] = raw["translated"]
    subtotals = {stage:sum(v.values()) for stage,v in prices.items()}
    total = sum(subtotals.values())
    same(total,sum(sum(raw[k].values()) for k in ("wholeFiles","generated","translated")),"token conservation")
    return dict(byStage=prices,tokens=subtotals,allTokens=total,generatedBytes=raw["generatedBytes"])
