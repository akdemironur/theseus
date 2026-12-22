"""Four serial, independently witnessed inputs to the first public attempt."""
import argparse
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_score as gate
from b1_score import ROOT, SEALS, c, key, need, raw, same, score

SELF = c.BASE + "b1_seals.py"
ENGINE, CONTRACTS, CLIENT, PUBLICATION = SEALS
lock, s = score.lock, score.s
wire = score.snapshot.encoded
LIMIT = 8 * 1024 * 1024


def jobs(root, src, reserved):
    """No policy, later digest or selection input is needed to reserve the commands."""
    gate.direct(root)
    for module, name in ((sys.modules[__name__], SELF), (gate, gate.SELF),
                         (lock, lock.TRANSFER + "lock.py"), (s, lock.TRANSFER + "selection.py"),
                         (score, lock.TRANSFER + "public_score.py"), (score.snapshot, score.snapshot.SELF)):
        path = ROOT / name
        need(Path(module.__file__).resolve() == path, "reader location")
        same(raw(path), src["files"][name]["sha256"], name)
    result = []
    for stage in SEALS:
        r = reserved[stage]
        same([r[k] for k in ("keys","lane","revision","condition")],
             [[stage],"serial",src["commit"],None], "seal scope")
        result.append(dict(r, output=stage, argv=[sys.executable, "-IB", SELF, stage],
                           env=dict(PATH="/usr/bin:/bin", LC_ALL="C.UTF-8", TZ="UTC",
                                    GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")))
    return result


def commitment(plan, roles):
    """Build all 23 role hashes from a public Git roster. Review and approval are separate."""
    s.exact(roles, s.LOCK, "roles")
    rev = lock.revision(plan)
    claims = {}
    for name, groups in roles.items():
        inputs = lock.material(name, groups, plan["source"]["files"])
        claims[name] = key(dict(schema=lock.SCHEMA, revision=rev, role=name, inputs=inputs))
    return dict(schema=lock.SCHEMA, revision=rev, roles=roles, lock=claims)


def action(stage, request):
    """The client sees two contract pins and its allowed inputs, never the selection pool."""
    if stage == ENGINE:
        s.exact(request, "document commitment", stage)
        doc = request["document"]
        result = lock.check(doc, request["commitment"])
        same(result["roles"], len(s.LOCK.split()), "role count")
        return dict(lock=c.digest(wire(doc)), commitment=result["lockSha256"])
    s.pin(request["previous"])
    if stage == CONTRACTS:
        s.exact(request, "contracts previous", stage)
        s.hashes(request["contracts"], s.LIBS[:2])
        kind, data = "contracts", request["contracts"]
    elif stage == CLIENT:
        s.exact(request, "contracts previous author allowed", stage)
        s.check_script()
        s.hashes(request["contracts"], s.LIBS[:2])
        s.token(request["author"])
        s.pin(request["allowed"])
        kind = "script"
        data = dict(script=s.SCRIPT, author=request["author"], contracts=request["contracts"],
                    allowed=request["allowed"])
    else:
        need(stage == PUBLICATION, "unknown gate")
        s.exact(request, "policy previous", stage)
        kind, data = "publication", key(request["policy"])
    return dict(seal=dict(kind=kind, previous=request["previous"], data=data))


def decode(buf):
    need(0 < len(buf) <= LIMIT, "input size")
    value = json.loads(buf, parse_float=lambda _: None)
    same(buf == wire(value), True, "canonical input")
    return value


def direct_file(folder, name):
    f = folder/name
    need(f.stat().st_size <= LIMIT, "seal size")
    h = raw(f)
    data = f.read_bytes()
    same(c.digest(data), h, "metadata during inspection")
    return data


def proposal(stage, request, previous, revision):
    """Only the supervisor supplies previously checked facts."""
    same(list(previous), list(SEALS[:SEALS.index(stage)]), "prerequisite order")
    need(len(wire(request)) <= LIMIT, "request size")
    result = action(stage, request)
    if stage == ENGINE:
        same(request["document"]["revision"], revision, "frozen revision")
    elif stage != CONTRACTS:
        events = [previous[n]["event"] for n in previous if n != ENGINE]
        same(request["previous"], key(events[-1]), "previous event")
        engine = previous[ENGINE]["document"]["lock"]
        if stage == CLIENT:
            same(request["contracts"], events[0]["data"], "client contracts")
            same(request["allowed"], engine["visibleInputs"], "client visibility")
        else:
            policy = request["policy"]
            same(policy["lock"], engine, "published roles")
            same(key(policy), events[0]["previous"], "precommitted policy")
            same(policy["contracts"], events[0]["data"], "published contracts")
            same(policy["actors"]["client"], events[1]["data"]["author"], "author")
    return result


def observation(root, job, review, request, previous, revision, clock):
    """Reconstruct a successful b1_score receipt before hashing it into the next event."""
    stage = job["output"]
    s.pin(review)
    s.exact(clock, "startNs endNs utcStartNs utcEndNs", "seal clock")
    for k, stamp in previous.items():
        same([stamp["stage"], stamp["review"], stamp["revision"]],
             [k,review,revision], "prior review")
    for a,b in [("startNs","endNs"), ("utcStartNs","utcEndNs")]:
        lo, hi = clock[a], clock[b]
        need(type(lo) is type(hi) is int and 0 < lo < hi and
             all(e["clock"][b] <= lo for e in previous.values()), "seal chronology")
    extra = proposal(stage, request, previous, revision)
    folder = root/stage
    out = direct_file(folder, "stdout")
    err = direct_file(folder, "stderr")
    need(out == wire(extra) and not err, "seal diagnostic")
    return dict(schema=gate.SCHEMA, command=key(job), review=review, cwd=str(ROOT), exit=0,
                stdout=c.digest(out), stderr=c.digest(err), **clock, **extra)


def material(stage, request, previous, receipt):
    """Compute side files only after the raw event receipt is immutable."""
    if stage == ENGINE:
        return {"lock.json": wire(request["document"])}
    if stage != PUBLICATION:
        return {}
    events = [previous[k]["event"] for k in (CONTRACTS, CLIENT)]
    events.append(dict(**receipt["seal"], evidence=c.digest(wire(receipt))))
    prefix = dict(policy=request["policy"], events=events)
    s.validate_publication(prefix, key(prefix["policy"]), key(events[-1]),
                           previous[ENGINE]["receipt"]["commitment"])
    data = wire(prefix)
    need(len(data) <= LIMIT, "published prefix size")
    return {"prefix.json":data}


def target(job, revision):
    stage = job["output"]
    need(stage in SEALS and job["keys"] == [stage], "unreviewed seal")
    same(job["revision"], revision["commit"], "command revision")
    return stage


def produce(root, job, review, request, previous, revision, invoke,
            clock=time.monotonic_ns, utc=time.time_ns):
    """For a reviewed job. The supervisor owns invocation, time limits and stamps."""
    gate.direct(root)
    stage = target(job, revision)
    s.pin(review)
    proposal(stage, request, previous, revision)
    folder = root/stage
    folder.mkdir(mode=0o700)
    with (folder/"stdout").open("xb") as out, (folder/"stderr").open("xb") as err:
        start, start_utc = clock(), utc()
        status = invoke(job, wire(request), out, err)
        end_utc, end = utc(), clock()
    need(type(status) is int and status == 0, "seal command failed")
    times = dict(startNs=start, endNs=end, utcStartNs=start_utc, utcEndNs=end_utc)
    row = observation(root, job, review, request, previous, revision, times)
    data = wire(row)
    with (folder/"receipt.json").open("xb") as f:
        f.write(data)
    for name, buf in material(stage, request, previous, row).items():
        with (folder/name).open("xb") as f:
            f.write(buf)
    return dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=c.digest(data))


def check(root, job, review, request, previous, revision, before):
    """Job, review, request, revision, earlier verdicts and stamp are external to the worker."""
    gate.direct(root)
    stage = target(job, revision)
    folder = root/stage
    data = direct_file(folder, "receipt.json")
    record = decode(data)
    clock = {k:record[k] for k in ("startNs","endNs","utcStartNs","utcEndNs")}
    receipt = observation(root, job, review, request, previous, revision, clock)
    need(wire(receipt) == data, "receipt differs")
    digest = c.digest(data)
    same(before, dict(command=key(job), startNs=clock["startNs"], endNs=clock["endNs"],
                      exit=0, sha256=digest), "external stamp")
    files = material(stage, request, previous, receipt)
    for name, expected in files.items():
        need(direct_file(folder, name) == expected, "wrong "+name)
    same(sorted(p.name for p in folder.iterdir()),
         sorted(["stdout","stderr","receipt.json",*files]), "seal files")
    result = dict(stage=stage, review=review, revision=revision, clock=clock, receipt=receipt,
                  before=before, acceptance=False, transferCredit=0)
    if stage == ENGINE:
        result["document"] = request["document"]
    else:
        result["event"] = dict(**receipt["seal"], evidence=digest)
        if stage == PUBLICATION:
            result["publication"] = key(result["event"])
    return result


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == ROOT and
         Path(__file__).resolve() == ROOT/SELF, "use python3 -IB in the reviewed project")
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("stage", choices=SEALS)
    stage = p.parse_args().stage
    request = decode(sys.stdin.buffer.read(LIMIT+1))
    sys.stdout.buffer.write(wire(action(stage, request)))


if __name__ == "__main__":
    main()
