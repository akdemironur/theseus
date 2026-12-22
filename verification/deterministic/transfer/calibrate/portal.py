"""Collect or check one public Series query or full link. No transfer or acceptance credit."""
import argparse
from dataclasses import replace
from hashlib import file_digest, new
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve()
if __name__ == "__main__" and (not sys.flags.isolated or not sys.dont_write_bytecode
                               or Path.cwd() != HERE.parents[4]):
    sys.exit("run python3 -IB from the project root")
sys.path.insert(0, str(HERE.parents[2]))
import b1_components as b
from b1_components import apps, digest, key, need, same
from b1_snapshot import ROOT, encoded, git


def now():
    return [time.monotonic_ns(), time.time_ns()]


def put(path, data):
    with path.open("xb") as f:
        f.write(data)


def read(path):
    data = apps.direct(path).read_bytes()
    obj = apps.parse(data)
    need(encoded(obj) == data, "noncanonical receipt " + str(path))
    return obj


def sha(path):
    with apps.direct(path).open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def inventory(root):
    files = {}
    def fail(exc):
        raise exc
    need(root.resolve(strict=True) == root and root.is_dir(), "indirect directory")
    for folder, dirs, names in os.walk(root, onerror=fail):
        need(not any((Path(folder)/d).is_symlink() for d in dirs), "directory alias")
        for name in names:
            f = Path(folder)/name
            files[f.relative_to(root).as_posix()] = sha(f)
    return files


def environment(cat):
    """Identify the installed SDK and tools. Their build remains a trusted prerequisite."""
    loaded = {str(Path(m.__file__).relative_to(ROOT)) for m in tuple(sys.modules.values())
              if getattr(m, "__file__", None) and Path(m.__file__).is_relative_to(ROOT)}
    loaded.add(str(HERE.relative_to(ROOT)))
    paths = loaded | set(cat["inputs"]) | {"lakefile.toml", "lake-manifest.json"}
    files = {path: sha(ROOT/path) for path in sorted(paths)}
    packages = {path: inventory(Path(path)) for path in b.EXTERNAL}
    for entries in packages.values():
        need(not any(name.startswith("Theseus/") for name in entries), "package SDK shadow")
        need(all(apps.file(m, ".olean") not in entries for m in cat["order"]), "package role shadow")
    sdk = {}
    for m in cat["sdk"]:
        path = apps.CHAIN[0]/apps.file(m, ".olean")
        need(not any(path.with_suffix(s).exists() for s in (".olean.private", ".olean.server", ".ir")),
             "unstaged companion " + m)
        sdk[m] = sha(path)
    tools = {}
    for name in b.TOOLS:
        path = Path(name).resolve(strict=True)
        need(path.is_file() and os.access(path, os.X_OK), "missing tool " + name)
        with path.open("rb") as f:
            tools[name] = dict(real=str(path), sha256=file_digest(f, "sha256").hexdigest())
    return dict(files=files, tools=tools, packages=packages, modules=sdk)


def version(commit, files):
    """Only the explicit commit and selected paths, without checking out or fetching objects."""
    same(git("rev-parse", "--show-toplevel").decode().strip(), str(ROOT), "repository")
    same(git("rev-parse", "--verify", commit+"^{commit}").decode().strip(), commit, "commit")
    tree = git("rev-parse", "--verify", commit+"^{tree}").decode().strip()
    raw = git("ls-tree", "--full-tree", "-z", commit, "--", *sorted(files))
    rows = raw.decode().split("\0")
    need(rows.pop() == "" and len(rows) == len(files), "missing tracked inputs")
    found = set()
    for row in rows:
        header, name = row.split("\t", 1)
        mode, kind, oid = header.split()
        need(name in files and name not in found and mode in ("100644", "100755") and kind == "blob",
             "unexpected Git entry")
        found.add(name)
        data = apps.direct(ROOT/name).read_bytes()
        blob = f"blob {len(data)}\0".encode() + data
        actual = new("sha1" if len(commit)==40 else "sha256", blob, usedforsecurity=False).hexdigest()
        same([actual, digest(data)], [oid, files[name]], "source version " + name)
    return tree


def execute(spec, folder):
    """One direct child group, original streams, artifact and wait4 measurements."""
    folder.mkdir()
    start, utc = now()
    late = False
    with (folder/"stdout").open("xb") as out, (folder/"stderr").open("xb") as err:
        with subprocess.Popen(spec["argv"], cwd=spec["cwd"], env=spec["env"], start_new_session=True,
                              stdin=subprocess.DEVNULL, stdout=out, stderr=err) as proc:
            try:
                signal.setitimer(signal.ITIMER_REAL, spec["seconds"])
                _, status, r = os.wait4(proc.pid, 0)
            except TimeoutError:
                late = True
                os.killpg(proc.pid, signal.SIGKILL)
                _, status, r = os.wait4(proc.pid, 0)
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
    end, utc_end = now()
    header = dict(startNs=start, utcStartNs=utc, endNs=end, utcEndNs=utc_end, command=spec,
                  userUs=round(r.ru_utime*1e6), systemUs=round(r.ru_stime*1e6),
                  peakKiB=r.ru_maxrss, exit=proc.returncode)
    put(folder/"status.json", encoded(dict(header=header, status=status, timeout=late)))
    artifact = spec["artifact"]
    if artifact and Path(artifact).exists():
        put(folder/"artifact", apps.direct(Path(artifact)).read_bytes())


def child(spec, folder):
    record = read(folder/"status.json")
    h = record["header"]
    same(h["command"], spec, "executed recipe")
    need(record["timeout"] is False and os.waitstatus_to_exitcode(record["status"]) == h["exit"],
         "child status or deadline")
    f = folder/"artifact"
    data = apps.direct(f).read_bytes() if f.exists() else None
    if spec["artifact"] and not h["exit"]:
        need(data is not None and sha(Path(spec["artifact"])) == digest(data), "changed output")
    return b.Child(h, apps.direct(folder/"stdout").read_bytes(), apps.direct(folder/"stderr").read_bytes(), data)


def external(cat, m):
    return {"Init"} | {x for n in [m,*cat["visible"][m]] for x in cat["edges"][n] if x not in cat["edges"]}


def probes(root, cat, packages, begin, launch=None):
    """Only direct roots of this scope. No application or installed project modules on this path."""
    base = root/"external"
    if launch:
        (base/"tmp").mkdir(parents=True)
    env = apps.env(base/"tmp")
    env["LEAN_PATH"] = os.pathsep.join(b.EXTERNAL)
    table, prices, tail = {}, {}, tuple(begin)
    roots = sorted(set.union(*(external(cat, m) for m in cat["order"])))
    for name in roots:
        spec = dict(kind="closure", env=env, cwd=str(ROOT), seconds=240, artifact=None,
                    argv=[str(apps.LEAN), "-j1", "--run", b.READER, "--closure", name])
        if launch:
            launch(spec, base/name)
        item = child(spec, base/name)
        h = item.header
        tail = b.first.draw.timing(h, tail)
        elapsed = h["endNs"] - h["startNs"]
        need(h["exit"] == 0 and not item.stderr and item.artifact is None and elapsed <= 240*10**9,
             "external inspection " + name)
        paths = {}
        for row in item.stdout.decode().splitlines():
            m, path = row.split("\t")
            rel = apps.file(m, ".olean")
            same([str(Path(r)/rel) for r, files in packages.items() if rel in files], [path], "package origin")
            need(m not in paths, "duplicate package member")
            paths[m] = path
        need(name in paths and "Init.Prelude" in paths, "incomplete probe")
        table[name] = paths
        prices[name] = dict(elapsedNs=elapsed, modules=len(paths), userUs=h["userUs"],
                            systemUs=h["systemUs"], peakKiB=h["peakKiB"])
    for paths in table.values():
        for name in table.keys() & paths.keys():
            need(table[name].items() <= paths.items(), "missing shared transitive")
    return table, prices, tail


def exact(plan, m, table, stdout):
    """Each closure is the union of the private graph and its external root readbacks."""
    cat = plan["catalog"]
    base = Path(plan["auth"]["out"])/m/"objects"
    expected = {n:str(base/apps.file(n, ".olean")) for n in [m,*cat["visible"][m]]}
    for name in external(cat, m):
        for n, path in table[name].items():
            same(expected.setdefault(n, path), path, "shadowed object")
    for row in stdout.decode().splitlines():
        n, path = row.split("\t")
        same(expected.pop(n, None), path, "duplicate or unexpected dependency")
    need(not expected, "omitted dependency " + str(sorted(expected)[:3]))


def stage(plan, request):
    name = request["request"]["target"]
    base = Path(plan["auth"]["out"])/name
    (base/"tmp").mkdir(parents=True)
    objects = base/"objects"
    (objects/apps.file(name, ".olean")).parent.mkdir(parents=True, exist_ok=True)
    for rel, item in request["objects"].items():
        data = apps.direct(Path(item["path"])).read_bytes()
        same(digest(data), item["sha256"], "prerequisite " + rel)
        f = objects/rel
        f.parent.mkdir(parents=True, exist_ok=True)
        put(f, data)
        f.chmod(0o400)
    return inventory(objects)


def records(root, plan, table, launch=None):
    """Regenerate every request from the fixed plan and the earlier physical outputs."""
    available, captures = {}, []
    for i, m in enumerate(plan["catalog"]["order"]):
        req = b.request(plan, i, available)
        raw, obj = root/"raw"/m, root/"work"/m/"objects"
        if launch:
            raw.mkdir(parents=True)
            put(raw/"request.json", encoded(req))
            before = stage(plan, req)
            same(before, {f:v["sha256"] for f,v in req["objects"].items()}, "staging")
        else:
            same(read(raw/"request.json"), req, "actual request")
            for rel, item in req["objects"].items():
                same([sha(Path(item["path"])), sha(obj/rel)], [item["sha256"]]*2, "stale prerequisite")
        children = []
        for spec in req["commands"]:
            dest = raw/spec["kind"]
            if launch:
                launch(spec, dest)
            entry = child(spec, dest)
            children.append(entry)
            if entry.header["exit"]:
                break
            if spec["kind"] == "closure":
                exact(plan, m, table, entry.stdout)
        after, vault = inventory(obj), key(inventory(raw))
        seal = root/(m+".json")
        if launch:
            note = b.statement(plan, req, before, after, children, vault, *now())
            pin = key([note, [b.identity(c) for c in children]])
            put(seal, encoded(dict(statement=note, authority=pin)))
        receipt = read(seal)
        note = receipt["statement"]
        same([note["after"],note["vault"]], [after,vault], "changed stage " + m)
        capture = b.Capture(note, children, receipt["authority"])
        item, _ = b.observe(plan, req, capture)
        available[m] = (item.event["execution"] or {}).get("object")
        captures.append(capture)
    for area in ("raw", "work"):
        same(sorted(x.name for x in (root/area).iterdir()), sorted(available), "role inventory")
    return captures


def controls(plan, table, captures):
    """Mutate copies after successful review. Recompute local statement digests for semantic controls."""
    def reject(f, reason):
        try:
            f()
        except ValueError as error:
            need(reason in str(error), "wrong rejection " + str(error))
            return
        raise ValueError("accepted mutation " + reason)
    available, tested = {}, []
    for i, capture in enumerate(captures):
        req = b.request(plan, i, available)
        m = req["request"]["target"]
        note = capture.statement
        available[m] = note["after"][apps.file(m, ".olean")]
        children = {c.header["command"]["kind"]:c for c in capture.children}
        data = children["closure"].stdout.splitlines(keepends=True)
        roots = external(plan["catalog"], m)
        transitive = set.union(*(set(table[n]) for n in roots)) - roots
        row = next(line for line in data if line.split(b"\t")[0].decode() in transitive)
        data.remove(row)
        reject(lambda: exact(plan, m, table, b"".join(data)), "omitted dependency")
        tested.append("omission/"+m)
        if m not in ("SeriesQuery", "RecurrenceCases", "SeriesAudit"):
            continue
        current = children["compile"]
        bad = current.stdout
        if m == "RecurrenceCases":
            bad = bad.replace(b"d=1 a=1 b=1", b"d=1 a=1 b=0")
        else:
            bad = b"".join(bad.splitlines(keepends=True)[:-1])
        changed = [replace(c,stdout=bad) if c is current else c for c in capture.children]
        updated = b.statement(plan,req,note["before"],note["after"],changed,note["vault"],
                              note["sealedNs"],note["utcSealedNs"])
        mock = b.Capture(updated,changed,key([updated,[b.identity(c) for c in changed]]))
        reject(lambda: b.observe(plan,req,mock),
               "recurrence relation" if m=="RecurrenceCases" else "unexpected diagnostics")
        tested.append("intercept" if m=="RecurrenceCases" else "dropped-report/"+m)
    return tested


def calibrate(root, mode, commit, stamps=None, launch=None):
    """A checker has no launcher and verifies the supplied two stamps independently."""
    need((launch is None) != (stamps is None), "choose collection or review")
    need(re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", commit), "full lowercase commit ID")
    need(root.is_absolute() and root.resolve()==root and not root.is_relative_to(ROOT)
         and not any(c.isspace() or c in ":\\" for c in str(root)), "direct external output path")
    begin = now()
    cat = b.catalog(mode)
    if launch:
        root.mkdir(mode=0o700)
    observed = environment(cat)
    if launch:
        tree = version(commit, observed["files"])
    else:
        origin = read(root/"origin.json")
        same([origin["commit"],origin["mode"],origin["inputs"]], [commit,mode,observed], "origin")
        begin = origin["begin"]
    table, preparations, tail = probes(root, cat, observed["packages"], begin, launch)
    external_vault = key(inventory(root/"external"))
    if launch:
        origin = dict(commit=commit,tree=tree,mode=mode,inputs=observed,external=external_vault,
                      begin=begin,start=now())
        put(root/"origin.json", encoded(origin))
    same(origin["external"], external_vault, "external probe vault")
    start = origin["start"]
    need(all(x<=y for x,y in zip(tail,start,strict=True)), "preparation chronology")
    src = dict(commit=commit,tree=origin["tree"],files={f:dict(sha256=v) for f,v in observed["files"].items()})
    sdk = dict(commit=commit,authority=key(origin),elapsedNs=start[0]-begin[0],
               roots={x:key(v) for x,v in observed["packages"].items()},modules=observed["modules"],
               tools={x:v["sha256"] for x,v in observed["tools"].items()})
    args = [src, root/"work", sdk, key(["public-local-only",mode,key(origin)]), *start, mode]
    plan = b.plan(*args)
    opening = key(plan)
    if launch:
        put(root/"plan.json", encoded(plan))
        print("opening", opening, flush=True)
    else:
        same([opening,key(read(root/"plan.json"))], [stamps[0]]*2, "opening")
    captures = records(root,plan,table,launch)
    result = b.audit(*args,captures,opening)
    # Other project Python modules are a separate exposure. Do not repeat the base reader charges.
    readers = {str(Path(m.__file__).relative_to(ROOT)) for m in (b, b.first, apps) if Path(m.__file__).is_relative_to(ROOT)}
    extras = set(observed["files"]) - set(cat["inputs"]) - readers
    result["additionalPython"] = {n:b.amount(n,apps.direct(ROOT/n).read_bytes()) for n in sorted(extras)
                                  if n.endswith(".py")}
    same({n:x["sha256"] for n,x in result["additionalPython"].items()},
         {n:observed["files"][n] for n in extras if n.endswith(".py")}, "controller drift")
    result["preparationIncluded"] = preparations
    result["signature"] = False
    result["controls"] = [] if result["misses"] else controls(plan,table,captures)
    closing = key(result)
    if launch:
        put(root/"result.json", encoded(result))
        print("closing", closing, flush=True)
    else:
        same([closing,key(read(root/"result.json"))], [stamps[1]]*2, "closing")
    return dict(scope=mode,revision=commit,roles=len(captures),children=result["costs"]["children"],
                externalProbes=len(preparations),controls=result["controls"],misses=result["misses"],
                acceptance=False,transferCredit=0,blindCredit=0)


def deadline(_signum, _frame):
    raise TimeoutError("child deadline")


def main():
    need(HERE == ROOT/b.V/"transfer/calibrate/portal.py", "wrong portal installation")
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = cli.add_subparsers(dest="action", required=True)
    for action in ("collect","check"):
        cmd = commands.add_parser(action)
        cmd.add_argument("mode", choices=["query","full"])
        cmd.add_argument("commit")
        cmd.add_argument("out", type=Path)
        if action == "check":
            cmd.add_argument("opening")
            cmd.add_argument("closing")
    args = cli.parse_args()
    if args.action == "collect":
        os.umask(0o077)
        signal.signal(signal.SIGALRM,deadline)
        data = calibrate(args.out,args.mode,args.commit,launch=execute)
    else:
        data = calibrate(args.out,args.mode,args.commit,[args.opening,args.closing])
    sys.stdout.buffer.write(encoded(data))
    if data["misses"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
