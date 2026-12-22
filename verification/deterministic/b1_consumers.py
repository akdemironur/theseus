"""Supervised package jobs. Derive the complete execution sequence from reviewed inputs."""
import os
from pathlib import Path
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_packages as packages
import b1_plain as plain
import b1_sdk as sdk
from b1_packages import c, digest, key, need, same, w

SELF = Path("verification/deterministic/b1_consumers.py")


def bundle(path, expected):
    """Check the authoritative recipe and every file, including the transitive headers."""
    c.exact(path, ["bundle.json", *("src/" + p for p, _ in expected["files"])])
    same(c.read(path / "bundle.json"), expected, "authorized bundle")
    for p, pin in expected["files"]:
        same(digest(path / "src" / p), pin, "authorized source " + p)
    return w.snapshot(path)


def source_boundary(folder, expected, created, installed):
    """Require exact package prefixes even when the final installations are byte-identical."""
    bundles = folder / "bundles"
    project = folder / "project"
    same(sorted(p.name for p in c.canonical(bundles).iterdir()), sorted(created), "created prefix")
    if installed:
        same([p.name for p in c.canonical(project).iterdir()], ["packages"], "consumer project")
        same(sorted(p.name for p in c.canonical(project / "packages").iterdir()),
             sorted(installed), "installed prefix")
    else:
        need(not os.path.lexists(project), "premature installation")
    for name in created:
        pin = bundle(bundles / name, expected[name])
        if name in installed:
            same(bundle(project / "packages" / name, expected[name]), pin, "installed content")


def produce(root, src, slot, job, review, sdk_pin, invoke, clock=time.monotonic_ns):
    """Invoke one reviewed job with a trusted supervisor and external filesystem isolation.

    The supervisor authenticates the slot and job, binds the SDK pin independently, and
    supplies invoke(step, stdout, stderr). It must hide the producer during consumption
    and retain failures and resource observations outside this job's directory.
    """
    need(re.fullmatch("[0-9a-f]{64}", review), "review pin")
    same(src["files"][str(SELF)]["sha256"], digest(w.ROOT / SELF), "consumer controller")
    direct = slot["arm"] == "plain-lake"
    adapter = plain if direct else packages
    kind = sdk.PLAIN if direct else sdk.SOURCE
    same(job, adapter.bind(root, src, slot, True), "approved consumer command")
    same(sdk.check_sdk(root, kind), sdk_pin, "approved SDK")
    folder = root / job["output"]
    case = slot["case"]
    target = packages.ORDER[case][-1]
    if direct:
        item, expected = plain.expected(src, case)
        boundaries = plain.setup(item)
        recipe = list(plain.steps(folder, item))
    else:
        expected = c.expectations(target)
        recipe = list(packages.steps(folder, case))
    for group in expected.values():
        for path, pin in group["pins"] + group["files"]:
            same(src["files"][path]["sha256"], pin, "approved input " + path)
    plans = [expected[n]["plan"] for n in c.GROUPS[target]]
    files = {p: w.ROOT / p for group in expected.values() for p,_ in group["files"]}
    c.declarations(files, plans)
    packages.include_orders(plans)
    start = clock()
    folder.mkdir(mode=0o700)
    if not direct:
        (folder / "bundles").mkdir()
    records, created, installed = [], [], []
    snapshot = None
    build = folder / "build"
    for name, cwd, env, argv in recipe:
        producer = name == "prepare" or name.startswith("create-")
        step = dict(name=name, cwd=str(cwd), env=env, argv=argv)
        need(producer == (cwd == w.ROOT), "consumer working directory")
        if not producer:
            need(str(w.ROOT) not in env.get("LEAN_PATH","").split(os.pathsep), "producer search path")
        if direct and not producer:
            same(w.snapshot(folder / "kit"), boundaries["prepare"][1], "changed source kit")
            if snapshot is None:
                need(not os.path.lexists(build), "premature build")
            else:
                same(w.snapshot(build), snapshot, "changed consumer project")
        if not direct:
            source_boundary(folder, expected, created, installed)
            if name == "verify":
                c.installed(folder / "project", target, expected)
            if name != "occurrences":
                need(not os.path.lexists(build), "premature build")
        out, err = packages.streams(folder, name)
        out.parent.mkdir(parents=True, exist_ok=True)
        lo = clock()
        try:
            with out.open("xb") as stdout, err.open("xb") as stderr:
                status = invoke(dict(step, producer=producer), stdout, stderr)
        except Exception as exc:
            w.write(folder / "failed.json", dict(command=key(job), pending=step, steps=records,
                    startNs=lo, endNs=clock(), error=type(exc).__name__))
            raise
        row = dict(step, startNs=lo, endNs=clock(), exit=status, stdout=digest(out), stderr=digest(err))
        records.append(row)
        if type(status) is not int or status or err.stat().st_size:
            w.write(folder / "failed.json", dict(command=key(job), steps=records))
            raise ValueError("failed package child " + name)
        if direct:
            row["snapshot"] = w.snapshot(folder / "kit" if producer else build)
            if name in boundaries:
                text, pin = boundaries[name]
                need(out.read_bytes() == (text + "\n").encode(), "setup acknowledgement " + name)
                same(row["snapshot"], pin, "source boundary " + name)
            if not producer:
                snapshot = row["snapshot"]
        elif producer or name.startswith("install-"):
            label = name.split("-", 1)[1]
            verb = "created" if producer else "installed"
            text = f"{verb} {label} v1 ({len(expected[label]['files'])} sources)\n"
            need(out.read_bytes() == text.encode(), "setup acknowledgement " + name)
            (created if producer else installed).append(label)
        elif name == "verify":
            snapshot = w.snapshot(build)
        else:
            same(w.snapshot(build), snapshot, "observer changed build")
    end = clock()
    same(sdk.check_sdk(root, kind), sdk_pin, "SDK during use")
    if direct:
        data = plain.supervisor(folder, item, job, review, start, end, records, sdk_pin)
    else:
        source_boundary(folder, expected, created, installed)
        data = packages.supervisor(folder, case, job, review, start, end, records, sdk_pin)
    path = folder / "receipt.json"
    w.write(path, data)
    stamp = dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=digest(path))
    check = plain.check_plain if direct else packages.check_source
    check(root, src, slot, job, review, stamp)
    return stamp
