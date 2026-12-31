"""Compare the standalone model, clean default build and installed SDK."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys


# Separate review pin for the model, checker and toolchain. Compare object
# digests between independent builds on the same toolchain.
INPUTS = "a976fe6955c798dba1bf3bc7691d805a5f26ced356edb038dfdbe4ff76c87614"
CHECKER = Path("scripts/Trust.lean")


def inventory(paths):
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p}\n" for p in sorted(paths))


def model(*cmd, **kwargs):
    return json.loads(subprocess.check_output([*cmd, "--model"], **kwargs))


def core():
    report = model("lake", "env", "lean", "--run", Path("..") / CHECKER, cwd="core")
    sources = [Path(name.replace(".", "/") + ".lean") for name in report["modules"]]
    files = inventory([*sources, CHECKER, Path("lean-toolchain"),
                       Path("core/lakefile.toml"), Path("core/lake-manifest.json")])
    print(files, json.dumps(report), sep="")
    if sha256(files.encode()).hexdigest() != INPUTS:
        raise SystemExit("Model, checker or toolchain changed. Review the standalone inputs.")
    return report


def closure(root):
    rows = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/ReplayInventory.lean", "--closure", root],
        text=True).splitlines()
    modules = dict(row.split("\t", 1) for row in rows)
    if root not in modules:
        raise SystemExit(f"Missing public root {root}")
    return {Path(name.replace(".", "/") + ".olean"): Path(path)
            for name, path in modules.items()
            if name.split(".")[0] in {"Main", "Theseus", "Batteries", "Iris", "Qq"}}


def compare(base, expected, pattern):
    actual = {p.relative_to(base) for p in base.rglob(pattern) if p.is_file()}
    if actual != set(expected):
        raise SystemExit(f"{base} missing {set(expected) - actual}, extra {actual - set(expected)}")
    for rel, original in expected.items():
        if (base / rel) != original and (base / rel).read_bytes() != original.read_bytes():
            raise SystemExit(f"Different compiler input {rel}")
    print(f"{base} · {len(actual)} objects")


def default():
    roots = {}
    for root in ["Theseus.SDK", "Main"]:
        local = {k: v for k, v in closure(root).items()
                 if k.parts[0] in {"Theseus", "Theseus.olean", "Main.olean"}}
        print(root, *sorted(map(str, local)), sep="\n")
        roots.update(local)
    compare(Path(".lake/build/lib/lean"), roots, "*.olean")
    sources = [p.with_suffix(".lean") for p in roots]
    lines = sum(len(p.read_bytes().splitlines()) for p in sources)
    print(f"Default union · {len(roots)} modules · {lines} physical lines")
    forbidden = {"Applications", "Inputs", "Trial", "Repairability", "Query", "ScalarInfer"}
    for p in roots:
        if forbidden.intersection(p.with_suffix("").parts):
            raise SystemExit(f"Unexpected study or generator in default build: {p}")
    if len(roots) > 250 or lines > 40000:
        raise SystemExit("Default build exceeds 250 modules or 40,000 lines")
    print(inventory(sources), end="")


def installed(sdk):
    lib = sdk / "lib/lean"
    if (sdk / CHECKER).read_bytes() != CHECKER.read_bytes():
        raise SystemExit("Installed checker differs from reviewed source")
    # Resolve Lean in the checkout, then remove checkout objects from LEAN_PATH.
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
    actual = model(lean, "--run", CHECKER, cwd=sdk, env=dict(os.environ, LEAN_PATH=str(lib)))
    if actual != core():
        raise SystemExit(f"Installed model differs from standalone build: {actual}")
    objects = closure("Theseus.SDK")
    # A split Lean module also supplies server/private levels and executable IR.
    for rel, path in list(objects.items()):
        if path.with_suffix(".olean.server").exists():
            for suffix in [".olean.server", ".olean.private", ".ir", ".ir.sig"]:
                objects[rel.with_suffix(suffix)] = path.with_suffix(suffix)
    compare(lib, objects, "*")
    for file in sorted(sdk.rglob("*")):
        if file.is_file():
            rel = file.relative_to(sdk)
            print(sha256(file.read_bytes()).hexdigest(), rel)
            if lib in file.parents:
                continue
            original = Path(".lake/build") / rel if rel.parts[0] == "bin" else rel
            if file.read_bytes() != original.read_bytes():
                raise SystemExit(f"Installed source differs from checkout: {rel}")


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["core"]:
            core()
        case ["default"]:
            default()
        case ["installed", directory]:
            installed(Path(directory).resolve(strict=True))
        case _:
            raise SystemExit("usage: python3 tests/boundary.py core | default | installed SDK")
