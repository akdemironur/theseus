"""Export a relocatable plain Lake consumer and stage the additional client separately."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns

HERE = Path(__file__).resolve().parent
BASE = Path("verification/deterministic")
AUDIT = BASE / "package-audit"
ORDER = {"install-a": ["A"], "install-b": ["B"],
         "install-ab": ["A", "B", "Both"], "install-ba": ["B", "A", "Both"]}
SIZES = {"A": (6, 26, 39), "B": (6, 24, 31), "Both": (24, 84, 111)}
SCHEMA = "theseus.plain-lake/1"


def need(ok, why):
    if not ok:
        raise ValueError(why)


def direct(path):
    need(path.is_absolute() and path.resolve() == path and not set(":\n\r\\").intersection(str(path)),
         f"use direct absolute paths: {path}")
    return path


def read(path):
    need(direct(path).is_file() and not path.is_symlink(), f"missing file {path}")
    return path.read_bytes()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def emit(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data if isinstance(data, bytes) else
                     (json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False)+"\n").encode())


def report(files):
    return {str(k):sha(v) for k,v in sorted(files.items())}


def snapshot(root):
    files = {}
    for f in direct(root).rglob("*"):
        need(not f.is_symlink(), "indirect member")
        if f.is_dir():
            continue
        need(f.stat().st_nlink == 1, "aliased member")
        files[str(f.relative_to(root))] = sha(read(f))
    return files


def copy_parts(kit, project, contents, labels):
    for label in labels:
        for file, pin in contents[label].items():
            data = read(kit / label / file)
            need(sha(data) == pin, "source drift " + file)
            emit(project / file, data)


def reader(base):
    sys.path.insert(0, str(base / AUDIT))
    import check as c
    need(c.ROOT == base and Path(c.__file__) == base / AUDIT / "check.py", "wrong recipe reader")
    return c


def shape(c, plans):
    mods, charges = [], {}
    for p in plans:
        for m in c.module_list(p):
            need(m not in charges, "duplicate module " + m)
            mods.append(m)
            charges[m] = p["name"]
    names = ["PackageAudit", *mods, *c.TOOLS]
    claims = [k for p in plans for k in p["roots"] + p["controls"]]
    schedule = list(c.schedule(plans, False))
    c.same(schedule[-1][3], ["-v", *names], "replay order")
    compiled = [n for _, n, cmd, *_ in schedule if cmd == "lean"]
    need(Counter(compiled) == Counter(names) and len(names) == len(set(names))
         and len(claims) == len(set(claims)), "coverage")
    need((len(claims),len(names),len(schedule)) == SIZES[plans[-1]["name"]], "reviewed sizes")
    allocation = {}
    for role,n,*_ in schedule:
        name = n.split("-",1)[1] if role in ("write","check") else n
        need(n not in allocation, "duplicate stage")
        allocation[n] = charges.get(name, "shared")
    return dict(replay=names, claims=claims, jobs=list(allocation), charge=allocation)


def prepare(base, case, kit):
    """The only operation reading application sources from the producer."""
    c = reader(base)
    order = ORDER[case]
    bundles = [c.inventory(n) for n in c.GROUPS[order[-1]]]
    plans = [b["plan"] for b in bundles]
    files = {p:base/p for b in bundles for p,_ in b["files"]}
    c.declarations(files,plans)
    profile = shape(c, plans)
    content = {}
    for b in bundles:
        label = b["plan"]["name"]
        content[label] = {p:read(base/p) for p,_ in b["files"]}
        c.same(report(content[label]),dict(b["files"]), "source hashes")
    lean = read(base / "lean-toolchain")
    content["common"] = {
        "lean-toolchain":lean, "lakefile.toml":b'name = "consumer"\n',
        "lake-manifest.json":b'{"version":"1.3.0","packagesDir":".lake/packages","packages":[],'
                             b'"name":"consumer","lakeDir":".lake","fixedToolchain":false}\n'}
    for mod in c.TOOLS:
        src = mod.replace(".","/")+".lean"
        content["common"][src] = read(base / src)
    modules = [m for p in plans for m in c.module_list(p)]
    content["audit"] = {"PackageAudit.lean":c.audit_source(plans,modules).encode(),
                        "inputs.json":c.encoded(bundles)+b"\n"}
    contents = {label:report(items) for label,items in content.items()}
    need(not direct(kit).is_relative_to(base) and not os.path.lexists(kit), "new external kit")
    kit.mkdir(mode=0o700)
    for label, items in content.items():
        for p,data in items.items():
            emit(kit / label / p, data)
    emit(kit/"plain_lake.py", read(Path(__file__).resolve()))
    for f in ("check.py","Occurrences.lean"):
        emit(kit/AUDIT/f,read(base/AUDIT/f))
    emit(kit/"kit.json",dict(schema=SCHEMA, case=case, order=order, files=snapshot(kit),
                             contents=contents, coverage=profile))
    return sha(read(kit/"kit.json"))


def authenticate(kit,pin):
    raw = read(kit/"kit.json")
    need(sha(raw) == pin,"kit pin")
    item = json.loads(raw)
    need(item["schema"] == SCHEMA and ORDER[item["case"]] == item["order"], "recipe")
    need(snapshot(kit) == dict(item["files"], **{"kit.json":pin}), "kit inventory")
    return item


def parts(item, complete):
    names = [n for n in item["order"] if n != "Both"]
    return ["common", *item["order"], "audit"] if complete else ["common", *names]


def installed(out,item,complete):
    expected = {k:v for n in parts(item,complete) for k,v in item["contents"][n].items()}
    need(expected == snapshot(out),"installed source inventory")
    return expected


def install(kit, item, out, add):
    need(not direct(out).is_relative_to(kit) and not kit.is_relative_to(out), "overlapping sources")
    combined = "Both" in item["order"]
    if add:
        need(combined, "no additional client")
        installed(out,item,False)
        labels = ["Both","audit"]
    else:
        out.mkdir(mode=0o700)
        labels = parts(item,not combined)
    copy_parts(kit,out,item["contents"],labels)
    installed(out,item,add or not combined)
    return labels


def commands(c,plans,out,sdk,prefix):
    """Materialize the ordinary child commands. Never execute a submitted command."""
    roots = [sdk/".lake/packages"/n/".lake/build/lib/lean" for n in ("Qq","batteries","iris/Iris")]
    roots += [sdk/".lake/build/lib/lean",prefix/"lib/lean"]
    for role,n,cmd,args,local,artifact in c.schedule(plans,False):
        if cmd == "lean":
            args[4] = str(out/artifact)
        elif cmd != "leanchecker":
            need(role in ("write","check"),"unsupported executable")
            cmd = str(sdk/".lake/build/bin/theseus")
        search = [*(out/d for d in local), *roots]
        yield n, dict(cmd=cmd,args=args,cwd=str(out),LEAN_PATH=os.pathsep.join(map(str,search))), artifact


def context(kit,item,out,sdk,prefix):
    c = reader(kit)
    need(all(direct(p).is_dir() for p in [out,sdk,prefix]),"missing build roots")
    need(all(not a.is_relative_to(b) and not b.is_relative_to(a) for a,b in
             [(sdk,kit),(out,kit),(out,sdk)]), "nonisolated SDK or project")
    for p in ("examples/deterministic","tests/framework/clients","scripts/SourcePackage.lean"):
        need(not os.path.lexists(sdk/p),"producer in SDK: "+p)
    tool = read(out/"lean-toolchain").decode().strip().replace("/","--").replace(":","---")
    need(prefix.name==tool,"toolchain identity")
    expected = installed(out,item,True)
    plans = [b["plan"] for b in c.read(out/"inputs.json")]
    c.same([p["name"] for p in plans],c.GROUPS[item["order"][-1]],"dependencies")
    c.declarations({p:out/p for p in expected},plans)
    c.same(shape(c,plans),item["coverage"],"compiled inventory")
    jobs = list(commands(c,plans,out,sdk,prefix))
    search = next(r["LEAN_PATH"] for n,r,_ in jobs if n.startswith("write-"))
    for d in map(Path,search.split(os.pathsep)):
        need(direct(d).is_dir(),"missing support root")
        for m in item["coverage"]["replay"]:
            need(not os.path.lexists(d/(m.replace(".","/")+".olean")), "shadowed module "+m)
    need(read(out/"lean-toolchain")==read(sdk/"lean-toolchain"),"wrong SDK toolchain")
    return c,plans,jobs,expected,search


def execute(kit,item,out,sdk,prefix):
    """Invoke under the plain consumer's lake env, with no inherited producer paths."""
    c,plans,jobs,expected,search = context(kit,item,out,sdk,prefix)
    need(Path.cwd()==out and str(out/".lake/build/lib/lean") in os.environ["LEAN_PATH"].split(":"),
         "use lake env in the installed consumer")
    env = dict(PATH=f"{prefix}/bin:/usr/bin:/bin", LANG="C.UTF-8", LC_ALL="C.UTF-8", TZ="UTC",
               HOME=str(Path.home()), CLANGXX="clang++-22", CXX="g++", LEAN_NUM_THREADS="1")
    (out/"native").mkdir()
    units = {t["mod"]:t for p in plans for t in p["translations"]}
    signatures = {}
    modules = {m for p in plans for m in c.module_list(p)}
    for name,command,artifact in jobs:
        logs = out/"logs"/name
        logs.mkdir(parents=True)
        emit(logs/"command.json",command)
        if artifact:
            dest = out/artifact
            dest.parent.mkdir(parents=True,exist_ok=True)
            need(dest.exists()==name.startswith("check-"),"unexpected artifact "+name)
        argv = [command["cmd"],*command["args"]]
        start = monotonic_ns()//1000000
        child = subprocess.run(argv,cwd=out,env=dict(env,LEAN_PATH=command["LEAN_PATH"]),capture_output=True)
        end = monotonic_ns()//1000000
        emit(logs/"stdout",child.stdout)
        emit(logs/"stderr",child.stderr)
        pin = sha(read(dest)) if artifact and not child.returncode else None
        emit(logs/"status.json",dict(startMs=start,endMs=end,elapsedMs=end-start,
                                      exit=child.returncode,sha256=pin))
        need(child.returncode==0 and not child.stderr,"failed "+name)
        text = child.stdout.decode()
        if name.startswith(("write-","check-")):
            phase,m = name.split("-",1)
            t = units[m]
            c.same(text,f"Checked {c.inputs(t)[0]} as {t['decl']} in {artifact}\n","translation "+m)
            if phase=="check":
                c.same(c.read(out/"logs"/("write-"+m)/"status.json")["sha256"],pin,"readback")
                sig = c.native(dest,t,out)
                k = t["headers"][0],*t["includes"]
                c.same(signatures.setdefault(k,sig),sig,"declaration table")
        elif name=="replay":
            need(Counter(text.splitlines())==Counter("replaying "+m for m in item["coverage"]["replay"]),
                 "replay scope")
        else:
            c.audit_text(name,read(out/command["args"][-1]).decode(),text,modules)
    for p,h in expected.items():
        need(sha(read(out/p))==h,"edited input "+p)
    emit(out/"verified.json",item["coverage"]["claims"])
    return dict(case=item["case"], coverage=item["coverage"], acceptance=False, ordinaryCredits=0)


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode,"use python3 -IB")
    parser = argparse.ArgumentParser(allow_abbrev=False)
    actions = parser.add_subparsers(dest="action",required=True)
    create = actions.add_parser("prepare")
    create.add_argument("case",choices=list(ORDER))
    create.add_argument("kit",type=Path)
    for name in ("first","add","verify"):
        p = actions.add_parser(name)
        p.add_argument("pin")
        p.add_argument("out",type=Path)
        if name=="verify":
            p.add_argument("sdk",type=Path)
            p.add_argument("prefix",type=Path)
    a = parser.parse_args()
    if a.action=="prepare":
        print(prepare(Path.cwd(),a.case,a.kit))
        return
    item = authenticate(HERE,a.pin)
    if a.action=="verify":
        print(json.dumps(execute(HERE,item,a.out,a.sdk,a.prefix),sort_keys=True))
    else:
        print(json.dumps(install(HERE,item,a.out,a.action=="add")))


if __name__=="__main__":
    main()
