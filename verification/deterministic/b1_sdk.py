"""Trusted local preparation and read-only checks for the two consumer SDKs."""
import importlib.util
import os
from pathlib import Path
import re
import sys

SELF = Path("verification/deterministic/b1_sdk.py")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from b1_coverage import key, need
from development import workflow as w
from development.workflow import digest, same

c = w.c
SOURCE = "source-sdk"
PLAIN = "plain-sdk"
OBSERVER = w.AUDIT / "Occurrences.lean"
LIBS = [Path(".lake/packages") / n / ".lake/build/lib/lean" for n in ("Qq", "batteries", "iris/Iris")]
LIBS.append(Path(".lake/build/lib/lean"))
CLI = Path(".lake/build/bin/theseus")


def tree(files):
    """Same identity as workflow.snapshot, including all and only necessary directories."""
    dirs = {str(d): None for name in files for d in Path(name).parents if d != Path(".")}
    need(not set(files).intersection(dirs), "file also directory")
    return key({**files, **dirs})


def support_modules():
    """Follow ordinary import headers from the pinned source bundles and audit tools."""
    bundles = c.expectations("Both")
    plans = [b["plan"] for b in bundles.values()]
    files = {p: w.ROOT/p for bundle in bundles.values() for p,_ in bundle["files"]}
    imports = c.declarations(files, plans)
    pending = {"Theseus.Declarations", *c.TOOLS}
    pending.update(n for ns in imports.values() for n in ns if n.partition(".")[0] == "Theseus")
    seen = set()
    while pending:
        mod = min(pending)
        pending.remove(mod)
        if mod in seen:
            continue
        seen.add(mod)
        need(not mod.startswith("Theseus.Applications."), "application in SDK " + mod)
        source = c.regular(w.ROOT/(mod.replace(".", "/") + ".lean")).read_text()
        names = re.findall(r"^import ([A-Za-z0-9_.]+)$", source, re.M)
        lines = source.splitlines()
        same(lines[:len(names)], ["import " + n for n in names], "SDK imports " + mod)
        need(not any(re.match(r"\s*(?:(?:public|meta)\s+)*import\b", line)
                     for line in lines[len(names):]), "nonstandard SDK header " + mod)
        pending.update(n for n in names if n.partition(".")[0] == "Theseus")
    return {m.replace(".", "/") for m in seen if m not in c.TOOLS}


def sdk_files(kind=PLAIN):
    """Return the exact restricted consumer SDK inventory from the trusted current build."""
    need(kind in (PLAIN, SOURCE), "unknown SDK")
    # SourcePackage.pins reads exactly c.PINS from the SDK cwd. The observer
    # is the only additional source and only imports Lean toolchain modules.
    names = [*c.PINS, str(OBSERVER)] if kind == SOURCE else ["lean-toolchain"]
    names.append(str(CLI))
    support = support_modules()
    for folder in LIBS:
        base = c.canonical(w.ROOT/folder)
        objects = []
        for f in base.rglob("*"):
            rel = f.relative_to(base)
            need(not f.is_symlink(), "indirect SDK object")
            if f.is_file() and (".olean" in f.suffixes or f.suffix in {".ir",".so"}):
                if folder == LIBS[-1] and str(rel).split(".", 1)[0] not in support:
                    continue
                if folder != LIBS[-1]:
                    need(rel.parts[0].split(".", 1)[0] not in {"Theseus", "tests"},
                         "project namespace in dependency " + str(rel))
                objects.append(str(folder/rel))
        need(objects, "missing trusted support " + str(folder))
        names.extend(sorted(objects))
    need({str(LIBS[-1]/(m+".olean")) for m in support} <= set(names), "missing SDK object")
    return {n:digest(w.ROOT/n) for n in names}


def stage_sdk(root, kind=PLAIN):
    """Supervisor operation after registry validation. Preserve a separately charged copy."""
    need(c.canonical(root).is_dir() and not root.is_relative_to(w.ROOT), "external SDK parent")
    files = sdk_files(kind)
    sdk = root / kind
    sdk.mkdir(mode=0o700)
    for name in sorted(files):
        dest = sdk/name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write((w.ROOT/name).read_bytes())
        dest.chmod(0o500 if dest == sdk/CLI else 0o400)
    pin = tree(files)
    same(w.snapshot(sdk), pin, "copied SDK")
    return pin


def check_sdk(root, kind):
    """Compare all copied contents with original, registry-checked support."""
    pin = tree(sdk_files(kind))
    sdk = root / kind
    same(w.snapshot(sdk), pin, "standalone SDK")
    need(os.access(sdk / CLI, os.X_OK), "SDK executable")
    return pin


def roots(sdk, prefix):
    return [sdk/d for d in LIBS] + [prefix/"lib/lean"]


def local_reader(name):
    """The sibling occurrences/ directory is also a Python namespace package."""
    need(name in ("check", "occurrences"), "unknown reader")
    path = c.regular(w.ROOT / w.AUDIT / (name + ".py"))
    spec = importlib.util.spec_from_file_location("consumer_" + name, path)
    module = importlib.util.module_from_spec(spec)
    saved = sys.path[:]
    try:
        spec.loader.exec_module(module)
    finally:
        sys.path[:] = saved
    need(name != "occurrences" or module.c is c, "unexpected package checker")
    return module


def readers(sdk):
    """Load private instances of the pinned *local* readers.
    Only redirect the CLI and support roots. Recipes and sources stay in the trusted tree.
    """
    need(sdk.name in (PLAIN, SOURCE), "unknown SDK reader")

    audit, occ = local_reader("check"), local_reader("occurrences")
    need(occ.c is c and audit.ROOT == c.ROOT == w.ROOT, "wrong trusted audit modules")

    def schedule(plans, selection):
        for role,name,cmd,args,dirs,obj in c.schedule(plans,selection):
            if role in ("write","check"):
                same(cmd,str(w.ROOT/CLI),"native verifier path")
                cmd = str(sdk/CLI)
            yield role,name,cmd,args,dirs,obj
    audit.schedule = schedule
    audit.search_roots = lambda prefix: [c.canonical(p) for p in roots(sdk,prefix)]
    occ.c = audit
    return audit,occ
