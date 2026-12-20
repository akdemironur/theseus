"""Partition selected_clients.py by family. Workers keep the original global ordinals.

The coordinator must authenticate the source and workers, check the allowed
build links and run the original selected_report.validate and campaign check
on the complete merge. A worker summary by itself is not campaign evidence.
"""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import shutil
import stat
import sys
from tempfile import mkdtemp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from predecessor import canonical, digest, read, require, same


SCRIPT = "44ae30cecde6c0e8d45802739cb63d2cf7ec579a904ffdb89f4632fccd679d1b"
COUNTS = dict(queue=20, ring=20, unique=19, list=19, history=19, mini=19, dynamic=21, refarray=20)
LINKS = {".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"}
PILOT = "20261218:0"


def descriptors(fresh, pilot=False):
    require(not (fresh and pilot), "pilot uses the completed comparison only")
    flags = ["--direct" if fresh else "--frozen"]
    if pilot:
        flags += ["--point", PILOT]
    return {"selected-" + f: ["python3", "-B", str(Path(__file__).resolve()), f, *flags] for f in COUNTS}


def layout(seed, tests, point):
    require(point in (None, PILOT) and (seed is None or point is None), "unexpected selection")
    settings = {}
    if seed is not None:
        require(type(seed) is int and seed >= 0 and type(tests) is int and tests > 0, "invalid draw plan")
        settings = dict(EPHYRA_SEED=str(seed), EPHYRA_TESTS=str(tests))
    names = {}
    first = 0
    for family, frozen in COUNTS.items():
        count = tests if seed is not None else 1 if point else frozen
        names[family] = [f"{i:03d}-{family}" for i in range(first, first + count)]
        first += count
    return names, settings


def worker(driver, family, point, direct):
    """One invocation of the original setup and trial functions in a private process."""
    same(list(driver.FAMILIES), list(COUNTS), "selected family order")
    tmp = canonical(os.environ["TMPDIR"])
    require(tmp.is_dir() and not any(tmp.iterdir()), "nonempty worker scratch")
    work = Path(mkdtemp(prefix="theseus-selected-", dir=tmp))
    print(work, flush=True)
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    params = {k: v for k, v in os.environ.items() if k.startswith("EPHYRA_") and k != "EPHYRA_REGRESSIONS_DIR"}
    seed = int(params["EPHYRA_SEED"]) if direct else None
    tests = int(params["EPHYRA_TESTS"]) if direct else None
    names, settings = layout(seed, tests, point)
    same(params, settings, "selected worker environment")
    driver.checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    driver.setup(work)
    cases = ([(c, key) for _, key, c in driver.draws(family)] if direct else driver.frozen(family, point))
    same(len(cases), len(names[family]), "selected worker count")
    base = driver.checked("lake", "env", "printenv", "LEAN_PATH").strip()
    selection = dict(family=[family], direct=direct, frozen=not direct, point=point)
    result = dict(selection=selection, planned=[driver.inputs(*pair) for pair in cases],
                  passed=[], failed=[], settings=settings)
    driver.write(work / "summary.json", result)
    for name, (case, key) in zip(names[family], cases, strict=True):
        require(case.family == family, "wrong selected family")
        # Global index zero only, even for a shard that starts with a nonzero draw.
        controls = name.startswith("000-") or key.endswith(":0")
        ok = driver.trial(work / name, case, key, base, controls)
        result["passed" if ok else "failed"].append(name)
        driver.write(work / "summary.json", result)
    require(not result["failed"], f"failed selected cases {result['failed']}")


def inventory(root):
    """Never traverse a build link. Include empty directories and the raw link target."""
    root = canonical(root)
    require(root.is_dir(), f"missing worker folder {root}")
    files = {}
    for path in root.rglob("*"):
        rel = str(path.relative_to(root))
        mode = path.lstat().st_mode
        if stat.S_ISLNK(mode):
            require(rel in LINKS, f"unexpected link {path}")
            value = os.readlink(path)
        elif stat.S_ISREG(mode):
            value = digest(path)
        else:
            require(stat.S_ISDIR(mode), f"unexpected special file {path}")
            value = None
        files[rel] = [mode, value]
    return files


def merge(parts, output, seed, tests, point=None, replay=False):
    """Assemble a single selected driver root, or verify it without writing."""
    names, settings = layout(seed, tests, point)
    same(sorted(parts), sorted(COUNTS), "selected part set")
    output = canonical(output)
    roots = [canonical(parts[f]) for f in COUNTS]
    require(len(set(roots)) == len(roots) and all(not output.is_relative_to(p) and
            not p.is_relative_to(output) for p in roots), "overlapping selected paths")
    if not replay:
        output.mkdir()
        (output / "regressions").mkdir()
    require(output.is_dir() and canonical(output / "regressions").is_dir(), "missing selected merge")
    selection = dict(family=[], frozen=seed is None, direct=seed is not None, point=point)
    merged = dict(selection=selection, settings=settings, planned=[], passed=[], failed=[])
    metadata = ["theseus", "versions.json"]
    layout_files = {*metadata, "summary.json", "regressions"}

    def copy(source, dest):
        before = inventory(source)
        if not replay:
            shutil.copytree(source, dest, symlinks=True)
        same(inventory(dest), before, f"selected copy {dest.name}")

    for index, (family, root) in enumerate(zip(COUNTS, roots, strict=True)):
        entries = names[family]
        same(sorted(p.name for p in root.iterdir()), sorted(layout_files | set(entries)), "selected worker files")
        summary = read(root / "summary.json")
        rows = summary["planned"]
        same(summary, dict(selection=dict(selection, family=[family]), settings=settings,
                           passed=entries, failed=[], planned=rows), "selected worker completion")
        same(len(rows), len(entries), "selected worker denominator")
        for file in metadata:
            expected = digest(root / file)
            if not replay and index == 0:
                shutil.copy2(root / file, output / file)
            same(digest(output / file), expected, f"selected {file}")
        copy(root / "regressions", output / "regressions" / family)
        for name, row in zip(entries, rows, strict=True):
            source = canonical(root / name)
            selected = read(source / "selection.json")
            same(row["case"]["family"], family, "selected family")
            same([selected["stage"], {k: selected[k] for k in row}, digest(source / "case.cpp")],
                 ["pass", row, row["source"]], "selected worker row")
            copy(source, output / name)
        merged["planned"].extend(rows)
        merged["passed"].extend(entries)
    data = (json.dumps(merged, sort_keys=True, indent=2) + "\n").encode()
    path = canonical(output / "summary.json")
    if not replay:
        with path.open("xb") as file:
            file.write(data)
    require(path.is_file() and path.read_bytes() == data, "changed merged summary")
    same(sorted(p.name for p in output.iterdir()), sorted(layout_files | set(merged["passed"])), "selected files")
    same(sorted(p.name for p in (output / "regressions").iterdir()), sorted(COUNTS), "regression folders")
    return dict(planned=len(merged["planned"]), passed=len(merged["passed"]),
                families={family: len(entries) for family, entries in names.items()})


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=COUNTS)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--frozen", action="store_true")
    mode.add_argument("--direct", action="store_true")
    parser.add_argument("--point", choices=[PILOT])
    args = parser.parse_args()
    root = canonical(Path.cwd())
    driver = canonical(root / "fuzz/selected_clients.py")
    require(digest(driver) == SCRIPT, "wrong selected driver")
    sys.path.insert(0, str(driver.parent))
    import selected_clients
    require(Path(selected_clients.__file__) == driver and selected_clients.ROOT == root, "wrong driver origin")
    worker(selected_clients, args.family, args.point, args.direct)


if __name__ == "__main__":
    main()
