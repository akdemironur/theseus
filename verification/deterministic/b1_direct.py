"""One approved supplemental public proof. The outer scheduler owns serial admission."""
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_barrier as barrier
import b1_coverage as c
import b1_public as public
import b1_resolver as resolver
from b1_barrier import integer, sha, same
from b1_coverage import fields, key, need
from warm import jobcost

SCHEMA = "theseus.b1-direct/1"


def _sources(src):
    for module, filename in ((jobcost, "warm/jobcost.py"), (barrier, "b1_barrier.py"),
                             (sys.modules[__name__], "b1_direct.py")):
        source = resolver.BASE / filename
        need(Path(module.__file__).resolve() == resolver.ROOT / source, "unreviewed module")
        resolver.source(src, source)


def _prepare(approval, owner, options, options_pin, policy, policy_pin, system, prior, spool):
    """prior is the authenticated immediate input subset, not files chosen by the worker."""
    pin, root = approval[4:]
    resolver.direct(spool)
    need(spool.is_dir() and spool.parent == root.parent and spool != root, "separate supervisor tree")
    opts = barrier.capture(options, options_pin)
    need(str(spool) != opts.get("joins"), "supervisor tree aliases edit checks")
    proposal = resolver.dispatch(*approval, opts, owner)
    same([proposal["review"], proposal["options"]], [pin, key(opts)], "dispatch context")
    need(all({"*", owner, *prior}.isdisjoint(blocked)
             for blocked in proposal["openPrerequisites"].values()), "unresolved predecessor")
    row = proposal["binding"]
    same([row["handler"], row["keys"], row["owner"]], ["public", [owner], owner], "public owner")
    registry_pin = sha(prior["registry"]["receipt"])
    specs, jobs, registered, src = public.prepare(*approval, opts["public"], system, registry_pin)
    _sources(src)
    name, = [k for k, job in jobs.items() if job["keys"] == [owner]]
    job = jobs[name]
    same([row["job"], row["digest"], job["lane"], job["condition"]],
         [job, key(job), "serial", None], "approved public command")
    shape = barrier.shape(dict(name=owner, keys=[owner], command=key(job), wave=integer(row["wave"], 1),
                               scope="review-gate", revision=job["revision"], lane="serial", output=job["output"]))
    schedule = barrier.capture(policy, policy_pin)
    same(schedule["review"], pin, "supervisor review")
    need(schedule["schema"] in (barrier.POLICY, barrier.RECOVERY_POLICY)
         and owner not in schedule.get("recovery", {}), "serial admission")
    budget, = [b for b in schedule["owners"] if b["name"] == owner]
    fields(budget, "name profile visibility reads maxWallNs maxPeakKiB")
    sha(budget["profile"])
    sha(budget["visibility"])
    # A bounded pidfd wait requires a finite supervisor deadline. Check exact ns again after wait.
    timeout = (integer(budget["maxWallNs"], 1) + jobcost.NS - 1) // jobcost.NS
    need(timeout * 1000 < 2**31, "pidfd deadline")
    if budget["maxPeakKiB"] is not None:
        integer(budget["maxPeakKiB"], 1)
    labels, reads = [], ["registry"]
    if specs[name].get("partial"):
        labels.append(public.PARTIAL)
        reads.extend(jobs[public.PARTIAL]["keys"])
    same(budget["reads"], reads, "required proof inputs")
    same(sorted(prior), sorted(reads), "prior records")
    before = {k: sha(prior[k]["receipt"]) for k in reads}
    not_before = max(integer(prior[k]["endNs"], 1) for k in reads)
    need(0 < registered <= prior["registry"]["endNs"], "registry interval")
    if labels:
        public.inspect(root, specs, {k: jobs[k] for k in labels}, pin, {reads[1]: before[reads[1]]},
                       system, registry_pin, registered)
        dep = barrier.capture(root/jobs[public.PARTIAL]["output"]/"receipt.json", before[reads[1]])
        need(dep["endNs"] <= prior[reads[1]]["endNs"], "partial interval")
    command = dict(args=job["argv"], cwd=str(public.c.ROOT), env=job["env"], timeout=timeout)
    request = dict(schema=SCHEMA, review=pin, options=options_pin, policy=policy_pin, system=key(system),
                   root=str(root), spool=str(spool), owner=shape, budget=budget, before=before,
                   notBeforeNs=not_before, command=command, monitor=jobcost.VERSION)
    return request, (name, specs, {k: jobs[k] for k in labels+[name]}, registered, system)


def prepare(*args):
    """Submit this specific descriptor to the supervisor for approval before dispatch."""
    return _prepare(*args)[0]


def _write(path, value):
    raw = c.encode(value)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return c.digest(raw)


def _run(launch, out, err):
    """Observe the immediate child while it owns this PID, before the monitor reaps it."""
    live = None

    def observe(pid):
        nonlocal live
        path = Path("/proc") / str(pid)
        # Don't persist any unexpected environment values. Missing observations cannot pass.
        try:
            live = dict(pid=pid, group=os.getpgid(pid), session=os.getsid(pid),
                        cwd=os.readlink(path/"cwd"), exe=os.readlink(path/"exe"),
                        argv=c.digest((path/"cmdline").read_bytes()),
                        env=c.digest(b"\0".join(sorted((path/"environ").read_bytes().split(b"\0")))),
                        atNs=monotonic_ns())
        except OSError as exc:
            live = dict(error=type(exc).__name__)

    result = jobcost.run(launch, out, err, stdin=subprocess.DEVNULL, observe=observe)
    return result, live


def _identity(command, pid, at):
    argv = b"".join(os.fsencode(x)+b"\0" for x in command["args"])
    env = sorted([b"", *(os.fsencode(k+"="+v) for k, v in command["env"].items())])
    return dict(pid=pid, group=pid, session=pid, cwd=command["cwd"],
                exe=str(Path(command["args"][0]).resolve(strict=True)),
                argv=c.digest(argv), env=c.digest(b"\0".join(env)), atNs=at)


def _usage(request, data):
    """Validate the native wait4 result, including the profile-specific deadline."""
    fields(data, "schema permit worker startNs endNs command wait live stdout stderr")
    same([data["schema"], data["permit"], data["command"]],
         [SCHEMA, key(request), request["command"]], "observed launch")
    result = data["wait"]
    fields(result, "code elapsedNs usage")
    u = result["usage"]
    same([result["code"], u["outcome"]], [0, "passed"], "direct process failure")
    fields(u, "outcome startNs endNs utcNs loadMilli pid killed userUs systemUs peakKiB")
    a, b = integer(u["startNs"], 1), integer(u["endNs"], 1)
    need(request["notBeforeNs"] <= integer(data["startNs"], 1) <= a < b <= integer(data["endNs"], 1),
         "direct interval")
    same(result["elapsedNs"], b-a, "wait clock")
    budget = request["budget"]
    need(data["endNs"]-data["startNs"] <= budget["maxWallNs"], "outer wall limit")
    need(integer(data["worker"], 1) != integer(u["pid"], 1) and u["killed"] is False, "child identity")
    need(isinstance(data["live"], dict) and "atNs" in data["live"], "missing live observation")
    at = integer(data["live"]["atNs"], 1)
    need(a <= at < b, "exec interval")
    same(data["live"], _identity(request["command"], u["pid"], at), "exec observation")
    need(type(u["loadMilli"]) is list and len(u["loadMilli"]) == 3, "load")
    for n in [*u["loadMilli"], u["userUs"], u["systemUs"]]:
        integer(n)
    integer(u["utcNs"], 1)
    peak = integer(u["peakKiB"], 1)
    need(budget["maxPeakKiB"] is None or peak <= budget["maxPeakKiB"], "outer peak limit")
    return u


def _receipt(request, data, folder, name):
    u = _usage(request, data)
    extra = {}
    if name != public.PARTIAL:
        for filename in ("manifest", "index"):
            extra[filename] = public.digest(public.canonical(folder/"trial"/(filename+".json")))
    for stream in ("stdout", "stderr"):
        path = folder/stream
        need(path.stat().st_nlink == 1, "aliased stream")
        same(public.digest(path), data[stream], stream)
    return dict(schema=public.SCHEMA, review=request["review"], command=request["owner"]["command"],
                cwd=request["command"]["cwd"], before=request["before"], startNs=u["startNs"],
                endNs=u["endNs"], exit=0, stdout=data["stdout"], stderr=data["stderr"], **extra)


def _paths(request, permit):
    same(key(request), sha(permit), "one-job authorization")
    output = request["owner"]["output"]
    return (Path(request["root"])/output, Path(request["spool"])/output)


def produce(*args, permit):
    """One direct process, never retry. Preserve the raw observation before interpreting results."""
    request, ctx = _prepare(*args)
    folder, records = _paths(request, permit)
    need(not os.path.lexists(folder), "occupied output")
    records.mkdir(mode=0o700)
    _write(records/"request.json", request)
    folder.mkdir(mode=0o700)
    launch = request["command"]
    try:
        with (folder/"stdout").open("xb") as out, (folder/"stderr").open("xb") as err:
            left = monotonic_ns()
            need(left >= request["notBeforeNs"], "premature admission")
            result, live = _run(launch, out, err)
            right = monotonic_ns()
        observation = dict(schema=SCHEMA, permit=permit, worker=os.getpid(), command=launch,
                           startNs=left, endNs=right, wait=result, live=live,
                           stdout=public.digest(folder/"stdout"), stderr=public.digest(folder/"stderr"))
        raw_pin = _write(records/"wait.json", observation)
        receipt = _receipt(request, observation, folder, ctx[0])
        pin = _write(folder/"receipt.json", receipt)
        return _check(request, ctx, permit, raw_pin, pin)
    except BaseException as exc:
        _write(records/"failed.json", dict(permit=permit, atNs=monotonic_ns(), error=type(exc).__name__))
        raise


def _check(request, ctx, permit, raw_pin, pin):
    folder, records = _paths(request, permit)
    same(sorted(p.name for p in records.iterdir()), ["request.json", "wait.json"], "record inventory")
    same(barrier.capture(records/"request.json", permit), request, "supervisor order")
    data = barrier.capture(records/"wait.json", raw_pin)
    name, specs, jobs, registered, system = ctx
    receipt = _receipt(request, data, folder, name)
    same(barrier.capture(folder/"receipt.json", pin), receipt, "outer receipt")
    owner, budget = request["owner"], request["budget"]
    visible = request["before"].copy()
    registry = visible.pop("registry")
    visible[owner["name"]] = pin
    public.inspect(folder.parent, specs, jobs, request["review"], visible, system, registry, registered)
    nested = None
    if name != public.PARTIAL:
        row, = barrier.capture(folder/"trial"/"index.json", receipt["index"])["rows"]
        nested = {k: row[k] for k in ("case", "modules", "stages", "elapsed_s", "peak_kib")}
    u = data["wait"]["usage"]
    lo, hi = data["startNs"], data["endNs"]
    inputs = {k: dict(receipt=v) for k, v in request["before"].items()}
    event = dict(owner=owner, profile=budget["profile"], visibility=budget["visibility"],
                 reads=[[k, request["before"][k]] for k in budget["reads"]], receipt=pin,
                 startNs=lo, endNs=hi, elapsedNs=hi-lo, exit=0, attempt=1, processes=1,
                 userUs=u["userUs"], systemUs=u["systemUs"], peakKiB=u["peakKiB"],
                 stdout=data["stdout"], stderr=data["stderr"], interval=[u["startNs"], u["endNs"]])
    barrier.cost(event, owner, budget, inputs, set(request["before"].values()))
    return dict(schema=SCHEMA, observation=raw_pin, worker=data["worker"], pid=u["pid"],
                event=event, nested=nested, acceptance=False, newBodyCredits=0)


def check(*args, permit, observation, receipt):
    """Use independent, externally retained pins. The full public and barrier readers remain required."""
    return _check(*_prepare(*args), permit, observation, receipt)
