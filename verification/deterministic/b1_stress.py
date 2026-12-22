"""Supervised Phase 6 scaling slots. No launcher or acceptance verdict.

The caller authenticates the review, supplies an isolated deadline-aware invoke
and seals each returned receipt digest before advancing to the next slot.
"""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import math
import os
from pathlib import Path
import re
import sys
from time import monotonic_ns
from types import SimpleNamespace as NS

ROOT = Path.cwd()
BASE = Path("verification/deterministic")
SELF = BASE / "b1_stress.py"
STRESS = BASE / "stress"
SCHEMA = "theseus.b1-stress/1"
AXES = dict(calls="queue", live="queue", branches="branches", prefix="failed-body")
ROWS = ["stress-" + a for a in AXES]
SIZES = (1, 2, 4, 8, 16)
ARMS = ("eager", "lazy")
LIMIT = 240
NS_LIMIT = LIMIT * 10**9
TOOL = "leanprover/lean4:v4.37.1"
PREFIX = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.1"
LEAN = PREFIX / "bin/lean"
CHECKER = PREFIX / "bin/leanchecker"
CLI = ROOT / ".lake/build/bin/theseus"
INSPECT = Path("scripts/ReplayInventory.lean")
LIB = Path(".lake/build/lib/lean")
SCRIPTS = ("axiom_report", "framework_measure", "framework_replay", "framework_stress")
PLANS = dict(calls="QueuePlan", live="QueuePlan", branches="BranchPlan", prefix="PrefixPlan")
MODULES = ("Library", "Program", "Proof", "Link", "Witness", "Audit")
PROFILES = {"proof", "adapter", "link"}
SOURCES = [SELF, BASE/"b1_coverage.py", BASE/"b1_order.py", BASE/"matrix/plan.json",
           "lean-toolchain", "tests/LogicDependencies.lean", "examples/library/queue.hpp",
           "examples/library/body_failure.cpp", "Theseus/Framework/LifetimeComposition.lean", INSPECT,
           *(Path("scripts")/(m+".py") for m in SCRIPTS),
           *(STRESS/name for name in ("check.py", "observe.py", "bodies.py", "Terms.lean",
                                      "Judgments.lean", "prefix/Audit.lean", "prefix/Link.lean")),
           *(STRESS/f/"fixtures.py" for f in ("queue", "branches", "prefix"))]


def need(value, message):
    if not value:
        raise ValueError(message)


def encode(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def key(x):
    return sha256(encode(x)).hexdigest()


def same(x, y, message):
    need(encode(x) == encode(y), message)


def direct(p):
    need(p.resolve(strict=True) == p and p.is_file() and p.stat().st_nlink == 1, "indirect " + str(p))
    return p


def digest(p):
    return sha256(direct(p).read_bytes()).hexdigest()


def parse(data):
    def unique(pairs):
        need(len(dict(pairs)) == len(pairs), "duplicate JSON key")
        return dict(pairs)
    x = json.loads(data, object_pairs_hook=unique)
    encode(x)
    return x


def family(axis):
    return "queue" if axis in ("calls", "live") else axis


def helpers(axis, arm):
    files = {}
    if axis == "prefix":
        files.update({"CompositionMode": Path("tests/framework/lifetime/CompositionMode.lean"),
                      "tests.framework.KernelDeps": Path("tests/framework/KernelDeps.lean")})
    if arm == "lazy":
        name = PLANS[axis]
        files[name] = STRESS / family(axis) / (name + ".lean")
    return files


def sources():
    return sorted({str(p) for p in SOURCES} |
                  {str(p) for axis in AXES for p in helpers(axis, "lazy").values()})


def review_sources(src):
    need((ROOT / SELF) == Path(__file__).resolve() and sys.flags.isolated and sys.dont_write_bytecode,
         "install at reviewed location and use python3 -IB at root")
    need((ROOT / "lean-toolchain").read_text().strip() == TOOL, "toolchain")
    for name in sources():
        same(digest(ROOT/name), src["files"][name]["sha256"], "adapter input " + name)


def row_keys(slots):
    """Use the full coverage.inventory map. No implicit paired promotion."""
    ids = [k for k, s in slots.items() if s["row"] in ROWS]
    expected = []
    for axis, case in AXES.items():
        row = "stress-" + axis
        promoted = any(slots[k]["row"] == row and slots[k]["protocol"] == "paired" for k in ids)
        for profile in (["compare", "paired"] if promoted else ["compare"]):
            for n in SIZES:
                for trial in range(1, 6 if profile == "paired" else 2):
                    for i, arm in enumerate(ARMS if trial % 2 else ARMS[::-1]):
                        for output in ("fresh", "repeat"):
                            identity = dict(row=row, case=case, history=None, edit=None, size=n,
                                            protocol=profile, trial=trial, order=i, arm=arm, output=output)
                            h = key(identity)
                            expected.append("slot/" + h)
                            s = slots[expected[-1]]
                            same({k:s[k] for k in identity}, identity, "stress identity")
                            same([s["slot"], s["lane"], s["condition"], s["controls"], s["replay"]],
                                 [h, "serial", None, ["proof:wrong-result","audit:missing-expected-root"],
                                  ["plan","operation","client","link","adequacy","witness"]], "stress policy")
    same(ids, expected, "incomplete or reordered stress series")
    return expected


def rows(slots):
    return [slots[k] for k in row_keys(slots)]


def roots(axis):
    proj = ROOT / LIB
    iris, qq, batteries = (ROOT / ".lake/packages" / p / LIB for p in ("iris/Iris", "Qq", "batteries"))
    if axis == "branches":
        return [qq, batteries, iris, proj, PREFIX / "lib/lean"]
    return [proj, iris, qq, batteries]


def local(axis, arm):
    return sorted([*MODULES, *(["Caller"] if axis == "branches" else []), *helpers(axis, arm)])


def environment(work, axis):
    return dict(PATH=f"{PREFIX}/bin:/usr/bin:/bin", HOME=str(Path.home()), TZ="UTC",
                LC_ALL="C.UTF-8", ELAN_TOOLCHAIN=TOOL, CLANGXX="clang++-22", LEAN_NUM_THREADS="1",
                TMPDIR=str(work), LEAN_PATH=os.pathsep.join(map(str, [work, *roots(axis)])))


def bind(root, src, slot):
    """Last local kernel command is the controller anchor. Never execute it alone."""
    need(root.is_absolute() and root.resolve(strict=True) == root and root.is_dir()
         and not root.is_relative_to(ROOT) and not re.search(r"[\s:\\\x00{}]", str(root)), "output root")
    axis = slot["row"].removeprefix("stress-")
    out = "stress-" + axis + "-" + slot["slot"]
    folder = root / out
    env = environment(folder/"work", axis)
    spec = dict(policy=key(slot), lane="serial", revision=src["commit"])
    return dict(keys=["slot/" + slot["slot"]], output=out, revision=src["commit"],
                lane="serial", condition=None, policy=key([spec]), env=env,
                argv=[str(CHECKER), "-v", *local(axis, slot["arm"])])


def jobs(root, src, slots):
    review_sources(src)
    return [bind(root, src, slots[k]) for k in row_keys(slots)]


def routes(slots, commands, reviewed):
    last = 0
    for k, job in zip(row_keys(slots), commands, strict=True):
        route = reviewed[k]
        same([job["keys"], route["command"], route["output"], route["ordinal"]],
             [[k], key(job), job["output"], 0], "stress route")
        need(route["kind"] in ("driver", "additional") and type(route["wave"]) is int
             and route["wave"] > last, "serial stress barrier")
        last = route["wave"]


def approved(release, snapshot, plan, review, pin, root):
    old = sys.path.copy()
    try:
        sys.path.insert(0, str(ROOT / BASE))
        import b1_coverage as cov
        need(Path(cov.__file__).resolve() == ROOT / BASE / "b1_coverage.py", "coverage import")
    finally:
        sys.path[:] = old
    reviewed = dict(cov.check(release, snapshot, plan, review, pin)["final"])
    lock = cov.read(review, pin)
    src = cov.read(snapshot, lock["snapshot"])["source"]
    _, matrix, panel = cov.policies()
    slots, _ = cov.inventory(matrix, panel, lock["decisions"])
    commands = jobs(root, src, slots)
    routes(slots, commands, reviewed)
    return src, slots, commands


def engines(axis, src):
    """Load reviewed producer and independent readers privately, before running children."""
    old = sys.path.copy()
    paths = {m:Path("scripts")/(m+".py") for m in SCRIPTS}
    paths.update(check=STRESS/"check.py", bodies=STRESS/"bodies.py", observe=STRESS/"observe.py",
                 fixtures=STRESS/family(axis)/"fixtures.py")
    saved = {n:sys.modules[n] for n in paths if n in sys.modules}
    try:
        sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / STRESS)]
        for name in paths:
            sys.modules.pop(name, None)
        for name, path in paths.items():
            spec = spec_from_file_location(name, ROOT/path)
            m = module_from_spec(spec)
            sys.modules[name] = m
            spec.loader.exec_module(m)
        a = NS(**{n:sys.modules[n] for n in paths})
        for name in a.fixtures.PINS:
            same(digest(ROOT/name), src["files"][name]["sha256"], "fixture input " + name)
        a.gen = a.fixtures.setup()
        need(a.gen is a.framework_stress and a.check.LEAN == LEAN and a.check.CLI == CLI, "generator")
        return a
    finally:
        sys.path[:] = old
        for name in paths:
            sys.modules.pop(name, None)
        sys.modules.update(saved)


def module_file(m, ext=".olean"):
    return m.replace(".", "/") + ext


def prepare(s, a):
    """Only use the assigned recipes. Compare both generated specifications before either run."""
    axis, n, arm = s["row"][7:], s["size"], s["arm"]
    def recipe(method):
        args = (n, method) if axis == "branches" else (axis, n, method)
        return a.fixtures.fixture(a.gen, *args)
    r, raw = recipe(arm)
    other, peer = recipe(ARMS[1-ARMS.index(arm)])
    for k in ("case", "answer", "roots", "statement"):
        same(r[k], other[k], "mismatched fixture " + k)
    need(r["arm"] == arm and r["case"] == f"stress-{axis}-{n:02}"
         and bool(r["nodes"]) == (arm == "lazy") and bool(other["nodes"]) != bool(r["nodes"]), "plan")
    header, = [p for p in raw if p.endswith(".hpp")]
    fixed = {header, "case.cpp", "Link.lean", "Witness.lean"}
    if axis == "branches":
        fixed.add("Caller.lean")
    need(raw.keys() == peer.keys() == fixed | {"Proof.lean", "Audit.lean", "Wrong.lean"}
         and all(raw[k] == peer[k] for k in fixed) and raw["Proof.lean"] != peer["Proof.lean"],
         "input equivalence")
    # check.NATIVE stores one translation per axis and size under the historical first arm.
    native, = [pins for (ax, size, _),pins in a.check.NATIVE.items() if (ax,size)==(axis,n)]
    anchors = {k:v.encode() for k,v in raw.items()}
    helper_cost = {}
    for m, path in helpers(axis, arm).items():
        data = direct(ROOT/path).read_bytes()
        anchors[module_file(m, ".lean")] = data
        helper_cost[m] = dict(path=str(path),bytes=len(data),**a.gen.size(path.name,data.decode()))
    targets, support, owners = a.observe.layout(axis, arm)
    same(sorted(targets + support), local(axis, arm), "replay coverage")
    same(sorted(owners), sorted("Stress." + k for k in r["roots"]), "root coverage")
    return NS(axis=axis, arm=arm, n=n, header=header, recipe=r, inputs=anchors,
              native=native, owners=owners, targets=targets, modules=local(axis,arm), helpers=helper_cost)


def steps(folder, job, p, a, reference):
    """reference is already sealed and separate. It is only read by Judgments after replay."""
    work = folder / "work"
    def step(name, cmd, artifacts=()):
        timed = ["/usr/bin/time", "-f", "%M", "-o", folder/"logs"/(name+".rss"), *cmd]
        return dict(name=name, cwd=str(ROOT), env=job["env"], argv=list(map(str,timed)),
                    seconds=LIMIT, artifacts=list(artifacts))
    for m in helpers(p.axis, p.arm):
        obj = module_file(m)
        # Keep the original helper limits. Only QueuePlan raised the default.
        cap = ["-DmaxHeartbeats=25000000"] if m=="QueuePlan" else []
        yield step("helper-"+m, [LEAN, "-j1", *cap, "-R", work, "-o",
                                 work/obj, work/module_file(m,".lean")], [obj])
    for name, cmd, obj in a.check.schedule(work, p.header, p.axis == "branches"):
        artifacts = [obj] if obj else []
        if name.startswith(("check-", "freshness-")):
            artifacts = [name.split("-")[1]+".lean"]
        if name in PROFILES:
            artifacts.append(name+".json")
        yield step(name, cmd, artifacts)
    yield step("terms", [LEAN,"-j1","--run",ROOT/STRESS/"Terms.lean",
                         *(work/module_file(m) for m in p.targets)])
    yield step("imports", [LEAN,"-j1","--run",ROOT/INSPECT,"--closure","Audit"])
    yield step("kernel", job["argv"])
    if reference:
        for mod in sorted(set(p.owners.values())):
            names = compared(p, mod)
            yield step("same-"+mod, [LEAN,"-j1","--run",ROOT/STRESS/"Judgments.lean",
                                     reference/module_file(mod), work/module_file(mod), *names])


def compared(p, mod):
    names = [name for name, owner in p.owners.items() if owner == mod]
    if p.axis == "prefix" and mod == "Proof":
        names.append("Stress.expected")
    return names


def raw_row(folder, step, lo, hi, code, timeout):
    """Record output identities immediately, including empty streams and a failed step."""
    work = folder / "work"
    files = [folder/"logs"/(step["name"]+"."+ext) for ext in ("out","err","rss")]
    files.extend(work/f for f in step["artifacts"])
    return dict(step=step, startNs=lo, endNs=hi, exit=code, timeout=timeout,
                files={str(f.relative_to(folder)):digest(f) for f in files if os.path.lexists(f)})


def timing(p, name, row, prev, hi, rss):
    duration = row["endNs"] - row["startNs"]
    need(all(type(row[k]) is int for k in ("startNs","endNs","exit"))
         and prev <= row["startNs"] < row["endNs"] <= hi, "stage clock")
    if row["timeout"] is True:
        need((p.axis,p.n,name,row["exit"]) == ("prefix",16,"proof",-9)
             and duration >= NS_LIMIT and rss == b"", "unrecognized stop")
        return None
    negative = name in ("wrong", "control")
    need(row["timeout"] is False and duration <= NS_LIMIT and row["exit"] == int(negative),
         "stage status " + name)
    prefix = b"Command exited with non-zero status 1\n" if negative else b""
    need(rss.startswith(prefix) and re.fullmatch(rb"[1-9][0-9]*\n",rss[len(prefix):]), "RSS " + name)
    return int(rss[len(prefix):])


def wrong(p, a, text):
    source = p.inputs["Wrong.lean"].decode()
    if p.axis in ("calls", "live") and p.arm == "eager":
        # Each push or local declaration contributes one tail to the tactic case.
        # The live variant includes the initial push and exposes the final size update.
        depth = p.n + (2 if p.axis == "calls" else 3)
        lhs = "23" if p.axis == "calls" else (
            'Applications.Bounded.getValue.write { id := "d9", root := 2, base := 1, size := 16 }.size [] 23')
        expected = ("Wrong.lean:8:54: error: unsolved goals\ncase body" + ".tail"*depth +
                    ".correct\nV : View\nspec : Spec program V\n⊢ " + lhs + " = 24\n")
        need(source.count("· = 24") == 1 and text == expected, "wrong eager Queue failure")
    else:
        a.check.wrong(p.axis, text, source)


def audit(p, a, text):
    """Independently remove the primary root. The denominator stays the original source."""
    names = []
    for line in text.splitlines():
        m = re.fullmatch(r"'Stress\.(\w+)' (depends on axioms: \[.+\]|does not depend on any axioms)", line)
        need(m is not None, "audit output")
        names.append(m[1])
    same(names, p.recipe["roots"], "audit inventory")
    code = p.inputs["Audit.lean"].decode()
    a.gen.check_axioms(code, text, "Stress")
    primary = "provider" if p.axis=="branches" else "caller"
    index = names.index(primary)
    removed = text.splitlines()
    del removed[index]
    try:
        a.gen.check_axioms(code, "\n".join(removed)+"\n", "Stress")
    except ValueError as e:
        need("missing or unexpected audit entries" in str(e) and primary in str(e), "other rejection")
        return dict(roots=names, missingRejected=primary)
    raise ValueError("accepted omitted stress root")


def native(p, name, stdout, data):
    mod = name.split("-")[1]
    deps = [p.header] if mod == "Library" else ["case.cpp", p.header]
    same(stdout, f"Checked {deps[0]} as Stress.{mod.lower()} in {mod}.lean\n", "native log")
    actual = sha256(data).hexdigest()
    same(actual, p.native[int(mod=="Program")], "native body")
    headers = re.findall(r"^-- (\S+) SHA256 ([a-f0-9]{64})$",data.decode(),re.M)
    same(headers[1:], [(k,sha256(p.inputs[k]).hexdigest()) for k in deps], "source labels")
    return actual


def charges(metrics, elapsed):
    """Mutually exclusive command times. All other costs stay visible in unassignedNs."""
    parts = dict(setup=0, native=0, proof=0, adapter=0, link=0, witness=0,
                 audit=0, control=0, observer=0, kernel=0, comparison=0)
    for name, row in metrics.items():
        if name.startswith("helper-") or name in ("library", "header", "program"):
            part = "setup"
        elif name.startswith(("import-", "check-", "freshness-")):
            part = "native"
        elif name in ("wrong", "control"):
            part = "control"
        elif name in ("terms", "imports"):
            part = "observer"
        elif name.startswith("same-"):
            part = "comparison"
        else:
            need(name in ("proof", "adapter", "link", "witness", "audit", "kernel"), "unknown gate")
            part = name
        parts[part] += row["elapsedNs"]
    need(elapsed >= sum(parts.values()), "incomplete time interval")
    return dict(stageNs=parts, unassignedNs=elapsed-sum(parts.values()))


def profile(a, text, raw):
    # The encoded totals do not become the evidence. Reconstruct both from raw outputs.
    parse(raw)
    samples = a.check.sampled(raw)
    times = a.gen.M.profile(text)["self_seconds"]
    need(samples > 0 and math.isfinite(samples) and times and
         all(v >= 0 and math.isfinite(v) for v in times.values()), "malformed profile")
    return dict(sampledHB=samples, selfSeconds=times)


def observer(p, a, work, text):
    objects = {m:work/module_file(m) for m in p.targets}
    lines = text.splitlines()
    entries, modules = a.observe.scan(lines, p.owners, objects)
    volumes = {}
    for m, line in zip(objects, lines, strict=True):
        decls = parse(line)["declarations"]
        if m in p.owners.values():
            volumes[m] = a.bodies.measure(decls)
    return dict(roots=entries, modules=modules, sums=volumes)


def closure(p, a, work, text):
    resolved = a.observe.resolve(text.splitlines(), work, p.modules)
    allowed = set(roots(p.axis)) | {PREFIX / "lib/lean", work}
    checked = {}
    for name, path in resolved.items():
        need(re.fullmatch(r"[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*", name) and
             any(path == r/module_file(name) for r in allowed)
             and path.resolve(strict=True)==path, "import path")
        if name in p.modules:
            checked[name] = digest(path)
    need("Init" in resolved and set(checked)==set(p.modules), "closure roots")
    return dict(size=len(resolved), paths=key({m:str(x) for m,x in resolved.items()}), local=checked)


def pins():
    tools = [LEAN, CHECKER, CLI, PREFIX/"bin/lake", Path("/usr/bin/clang++-22"), Path("/usr/bin/time")]
    return {str(p):sha256(p.resolve(strict=True).read_bytes()).hexdigest() for p in tools}


def exact(folder, names):
    need(folder.is_dir() and folder.resolve(strict=True)==folder, "indirect stress directory")
    actual = set()
    for f in folder.rglob("*"):
        need(not f.is_symlink(), "linked output")
        if not f.is_dir():
            direct(f)
            actual.add(str(f.relative_to(folder)))
    need(actual == names, "extra or missing output")


def validate(folder, job, p, a, reference, lo, hi, rows):
    """Reconstruct the complete step sequence and its measurements without launching a process."""
    need(type(lo) is type(hi) is int and 0 < lo < hi and rows, "attempt interval")
    work, logs = folder / "work", folder / "logs"
    names = {"work/"+n for n in p.inputs}
    for n, data in p.inputs.items():
        need(direct(work/n).read_bytes()==data, "changed fixture "+n)
    commands = list(steps(folder,job,p,a,reference))
    stopped = rows[-1]["timeout"] is True
    if stopped:
        commands = commands[:1+next(i for i,x in enumerate(commands) if x["name"]=="proof")]
    metrics, previous = {}, lo
    result = dict(status="proof-timeout" if stopped else "proved", native={}, translated={}, profiles={})
    for st, row in zip(commands, rows, strict=True):
        n = st["name"]
        observed = raw_row(folder,st,row["startNs"],row["endNs"],row["exit"],row["timeout"])
        same(observed,row,"different step or outputs "+n)
        logs_ = ["logs/"+n+"."+e for e in ("out","err","rss")]
        artifacts = ["work/"+f for f in st["artifacts"]] if not row["timeout"] else []
        need(set(row["files"])==set(logs_+artifacts), "incomplete outputs "+n)
        names.update(row["files"])
        stdout, stderr, rss = (direct(folder/rel).read_bytes() for rel in logs_)
        peak = timing(p,n,row,previous,hi,rss)
        previous = row["endNs"]
        metrics[n] = dict(elapsedNs=previous-row["startNs"], peakKiB=peak)
        out, err = stdout.decode(), stderr.decode()
        text = out+"\n"+err if err else out
        if row["timeout"]:
            need("error:" not in text and "warning:" not in text, "other proof failure")
            continue
        if n in ("wrong","control"):
            need(not(out and err), "split control diagnostic")
            wrong(p,a,out or err)
            result["wrongResultRejected"] = True
            continue
        for rel in st["artifacts"]:
            if rel.endswith(".olean"):
                obj = direct(work/rel)
                with obj.open("rb") as f:
                    need(f.read(14)==b"olean\x04\x014.37.1\0", "object format "+rel)
        need("error:" not in text and "sorryAx" not in text and "warning:" not in text, "diagnostics "+n)
        if n in PROFILES:
            result["profiles"][n] = profile(a,text,direct(work/(n+".json")).read_bytes())
            continue
        need(not err, "unexpected stderr "+n)
        if n.startswith(("check-", "freshness-", "import-")):
            mod = n.split("-")[1]
            data = direct(work/(mod+".lean")).read_bytes()
            result["native"][mod] = native(p,n,out,data)
            result["translated"][mod] = a.gen.size(mod+".lean",data.decode())
        elif n=="audit":
            result["audit"] = audit(p,a,out)
        elif n=="terms":
            result["terms"] = observer(p,a,work,out)
        elif n=="imports":
            result["closure"] = closure(p,a,work,out)
        elif n=="kernel":
            a.framework_replay.replay_outputs(out.splitlines(), p.modules)
            result["replayed"] = sorted(p.modules)
        elif n.startswith("same-"):
            same(out.splitlines(), compared(p, n[5:]), "changed judgment")
            result.setdefault("compared",[]).extend(out.splitlines())
        else:
            need(not out, "unexpected compiler output "+n)
    same(sorted(result["native"]), ["Library","Program"], "native coverage")
    if not stopped:
        same(sorted(result["profiles"]),sorted(PROFILES if p.axis=="branches" else PROFILES-{"adapter"}),
             "profile coverage")
        need(result.get("wrongResultRejected") and result["audit"] and result["terms"]
             and result["closure"] and result["replayed"], "incomplete stress checks")
        if reference:
            same(sorted(result["compared"]), sorted([*p.owners]+(["Stress.expected"] if p.axis=="prefix" else [])),
                 "judgment coverage")
    result.update(metrics=metrics, elapsedNs=hi-lo, stagesNs=sum(x["elapsedNs"] for x in metrics.values()),
                  peakObservedKiB=max(x["peakKiB"] or 0 for x in metrics.values()),
                  peakComplete=not stopped, charges=charges(metrics,hi-lo))
    return result, names


def put(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    with path.open("xb") as stream:
        stream.write(data)


def stamp(job, receipt, h):
    return dict(command=key(job), startNs=receipt["startNs"], endNs=receipt["endNs"],
                exit=receipt["steps"][-1]["exit"], status=receipt["view"]["status"], sha256=h)


def pinned(root, cmd, pin, review):
    dest = root / cmd["output"] / "receipt.json"
    raw = direct(dest).read_bytes()
    same(sha256(raw).hexdigest(),pin,"receipt digest")
    data = parse(raw)
    need(encode(data)+b"\n"==raw and data["schema"]==SCHEMA, "noncanonical stress receipt")
    same([data["review"], data["command"]],[review,key(cmd)], "different reviewed slot")
    return data


def mate(s, other):
    for k in ("row","case","protocol","size","trial","output"):
        same(s[k],other[k],"crossed opponent "+k)
    need(s["order"]==1 and other["order"]==0 and s["arm"]!=other["arm"],"wrong opponent")


def context(root, slots, commands, index, review, preceding):
    """Fresh and repeat have independent objects. Match only within one output and trial."""
    need(type(index) is int and 0 <= index < len(commands) and type(review) is str and
         re.fullmatch("[0-9a-f]{64}",review), "stress selection")
    job = commands[index]
    s = slots[job["keys"][0]]
    previous, end, peer, reference = None, 0, None, None
    if index:
        prior = commands[index-1]
        previous = preceding["sha256"]
        data = pinned(root, prior, previous, review)
        same(stamp(prior,data,previous), preceding, "preceding supervision")
        end = data["endNs"]
        if s["order"]==1:
            # Coverage order is first-fresh, first-repeat, second-fresh, second-repeat.
            need(index >= 2, "missing paired predecessor")
            other = commands[index-2]
            mate(s,slots[other["keys"][0]])
            peer = data["previous"]
            receipt = pinned(root,other,peer,review)
            status = receipt["view"]["status"]
            need(status in ("proved","proof-timeout"),"opponent not observed")
            if status=="proved":
                reference = root/other["output"]/"work"
                need(reference.resolve(strict=True)==reference, "indirect opponent")
                mods = receipt["view"]["terms"]["modules"]
                first = slots[other["keys"][0]]
                expected = local(s["row"][7:],first["arm"])
                if s["row"]=="stress-prefix":
                    expected = [m for m in expected if m not in ("CompositionMode","tests.framework.KernelDeps")]
                same(sorted(mods),expected,"opponent modules")
                for m, row in mods.items():
                    same(digest(reference/module_file(m)),row["sha256"],"changed opponent")
    else:
        need(preceding is None and s["order"]==0, "unexpected predecessor")
    return s, job, previous, end, peer, reference


def manifest(job, p, review, previous, peer, tools, lo, hi, records, view):
    return dict(schema=SCHEMA, review=review, command=key(job), previous=previous,
                opponent=peer, startNs=lo, endNs=hi, tools=tools, helperSources=p.helpers,
                recipe=p.recipe, steps=records, view=view, acceptance=False)


def produce(root, src, slots, commands, pin, index, preceding, invoke, clock=monotonic_ns):
    """One approved slot. invoke(step,out,err) writes separate raw streams and returns an int.
    Only a monitored 240 s process-group kill may return {exit:-9,timeout:true} instead.
    The supervisor seals the returned stamp even if its status is proof-timeout.
    """
    same(commands,jobs(root,src,slots),"stress jobs")
    s, job, previous, prior_end, peer, reference = context(root,slots,commands,index,pin,preceding)
    folder = root / job["output"]
    folder.mkdir(mode=0o700)
    lo, records = clock(), []
    need(lo >= prior_end and lo > 0, "overlapping attempt")
    step = None
    try:
        tools = pins()
        a = engines(s["row"][7:],src)
        p = prepare(s,a)
        work, logs = folder/"work", folder/"logs"
        logs.mkdir()
        for name,data in p.inputs.items():
            put(work/name,data)
        for st in steps(folder,job,p,a,reference):
            name = st["name"]
            for rel in st["artifacts"]:
                need(os.path.lexists(work/rel)==name.startswith(("freshness-","check-")),
                     "unexpected prior artifact "+name)
            start = clock()
            step = dict(descriptor=st, startNs=start)
            result = invoke(parse(encode(st)), logs/(name+".out"), logs/(name+".err"))
            end = clock()
            code = result if type(result) is int else result["exit"]
            timeout = type(result) is not int
            if timeout:
                same(result,dict(exit=-9,timeout=True),"unrecognized monitor outcome")
            row = raw_row(folder,st,start,end,code,timeout)
            records.append(row)
            step = None
            timing(p,name,row,lo,end,direct(logs/(name+".rss")).read_bytes())
            if timeout:
                break
            if name in ("wrong","control","audit"):
                out, err = ((logs/(name+"."+ext)).read_bytes().decode() for ext in ("out","err"))
                if name=="audit":
                    need(not err, "audit stderr")
                    audit(p,a,out)
                else:
                    need(not (out and err), "split control diagnostic")
                    wrong(p,a,out or err)
            if name.startswith(("import-","check-","freshness-")):
                native(p,name,(logs/(name+".out")).read_bytes().decode(),
                       direct(work/st["artifacts"][0]).read_bytes())
        view, names = validate(folder,job,p,a,reference,lo,clock(),records)
        exact(folder,names)
        same(pins(),tools,"changed stress tools")
        same(context(root,slots,commands,index,pin,preceding)[2:5],(previous,prior_end,peer),"changed predecessor")
        hi = clock()
        view.update(elapsedNs=hi-lo, charges=charges(view["metrics"],hi-lo))
        receipt = manifest(job,p,pin,previous,peer,tools,lo,hi,records,view)
        path = folder/"receipt.json"
        put(path,encode(receipt)+b"\n")
        return stamp(job,receipt,digest(path))
    except Exception as error:
        # An unexpected failure remains chargeable but cannot serve as an observation.
        put(folder/"failed.json",encode(dict(command=key(job),review=pin,previous=previous,startNs=lo,
                endNs=clock(),steps=records,pending=step,error=type(error).__name__))+b"\n")
        raise


def one(root,src,slots,commands,pin,index,preceding,signed):
    """Read from disk only. Call in series with independently authenticated stamps."""
    s, job, previous, prior_end, peer, reference = context(root,slots,commands,index,pin,preceding)
    same(bind(root,src,s),job,"stress command")
    h = signed["sha256"]
    data = pinned(root,job,h,pin)
    same(stamp(job,data,h),signed,"supervised attempt")
    folder = root / job["output"]
    lo, hi = signed["startNs"],signed["endNs"]
    need(lo>=prior_end,"overlap")
    a = engines(s["row"][7:],src)
    p = prepare(s,a)
    view, names = validate(folder,job,p,a,reference,lo,hi,data["steps"])
    expected = manifest(job,p,pin,previous,peer,pins(),lo,hi,data["steps"],view)
    same(expected,data,"different measurement")
    exact(folder,names|{"receipt.json"})
    same(digest(folder/"receipt.json"),h,"receipt drift")
    return dict(key=job["keys"][0], receipt=h, review=pin, startNs=lo,endNs=hi,
                opponent=peer, counts=p.recipe["counts"], nodes=len(p.recipe["nodes"]),
                sources=p.recipe["inputs"], helperSources=p.helpers, **view)


def summarize(slots, observations):
    """Keep stopped trials and both raw rows. No inferred ranking or promotion."""
    ids = row_keys(slots)
    same([r["key"] for r in observations],ids,"missing stress attempt")
    need(len({r["receipt"] for r in observations})==len(ids),"duplicate observation")
    pairs, failures, end = [], [], 0
    for i, row in enumerate(observations):
        s = slots[ids[i]]
        need(end <= row["startNs"] < row["endNs"] and row["elapsedNs"]==row["endNs"]-row["startNs"],
             "stress barriers")
        end = row["endNs"]
        if row["status"]=="proof-timeout":
            need(s["row"]=="stress-prefix" and s["size"]==16 and not row.get("replayed")
                 and not row.get("compared"), "incorrect timeout credit")
            failures.append(row["key"])
        else:
            need(row["status"]=="proved" and row["replayed"], "incomplete observation")
        if not s["order"]:
            need(row["opponent"] is None and not row.get("compared"),"unexpected reference")
            continue
        first = observations[i-2]
        mate(s,slots[first["key"]])
        same(row["opponent"],first["receipt"],"opponent receipt")
        same(row["native"],first["native"],"mismatched native programs")
        ok = row["status"]==first["status"]=="proved"
        need(bool(row.get("compared"))==ok,"missing or unsupported comparison")
        same(first["charges"]["stageNs"]["comparison"],0,"comparison before its peer")
        comparison = row["charges"]["stageNs"]["comparison"]
        need((comparison > 0)==ok,"comparison charge")
        pairs.append(dict(first=first["key"],second=row["key"],compared=ok,
                          comparisonNs=comparison,
                          chargedNs=first["elapsedNs"]+row["elapsedNs"]))
    stopped = sum(r["elapsedNs"] for r in observations if r["status"]=="proof-timeout")
    proved = sum(r["elapsedNs"] for r in observations if r["status"]=="proved")
    same(stopped+proved, sum(x["chargedNs"] for x in pairs), "series time")
    return dict(schema=SCHEMA,observations=observations,pairs=pairs,proofTimeouts=failures,
                complete=not failures,acceptance=False,proofTimeoutNs=stopped,provedNs=proved,
                chargedNs=stopped+proved)


def check(root,src,slots,commands,pin,stamps):
    same(commands,jobs(root,src,slots),"approved stress jobs")
    observations = []
    for i, (_,signed) in enumerate(zip(commands,stamps,strict=True)):
        observations.append(one(root,src,slots,commands,pin,i,stamps[i-1] if i else None,signed))
    return summarize(slots,observations)
