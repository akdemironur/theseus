"""Schedule independent cases of the frozen 527c565 replay protocol.

Only the worker calls Lean. The coordinator supplies its independently sealed
Lake path and one immutable source/build tree to all jobs. The original fresh
root and both of its coverage tests always run in the serial protocol.
"""
from argparse import Namespace
from hashlib import sha256
import json
import math
import os
from pathlib import Path
from shutil import copyfile
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from types import ModuleType

SCRIPT = "110c125d32e8b5ab5d04497f6e819c30fd9254cfba6945b8add9985efcae255d"
INSPECTOR = "ed73482d98c5c8fd37c9a88922eb03d739d953f24e5968b7cb726ac28fb3c875"
ADAPTER = Path(__file__).resolve()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def canonical(path):
    p = Path(path).absolute()
    require(p.resolve() == p and not p.is_symlink(), f"indirect replay path {p}")
    return p


def same(left, right, label):
    def encode(data):
        return json.dumps(data, sort_keys=True, allow_nan=False)
    require(encode(left) == encode(right), f"changed replay {label}")


def frozen(src):
    """Load the committed source bytes only. Never import a pyc or anything from a report."""
    src = canonical(src)
    path = canonical(src / "scripts/framework_replay.py")
    source = path.read_bytes()
    require(sha256(source).hexdigest() == SCRIPT, "wrong frozen replay reader")
    r = ModuleType("framework_replay")
    r.__file__ = str(path)
    exec(compile(source, str(path), "exec"), r.__dict__)
    # The frozen CLI takes these two paths from cwd. Checking may run elsewhere.
    r.ROOT = src
    r.MANIFEST = src / "verification/draws.tsv"
    require(r.INSPECTOR == src / "scripts/ReplayInventory.lean"
            and r.digest(r.INSPECTOR) == INSPECTOR, "wrong replay inspector")
    return r


def jobs(src, root):
    _, plan = frozen(src).case_plan(canonical(root))
    return [job["directory"] for job in plan]


def command(root, name, out, lean_path):
    return ["python3", "-B", str(ADAPTER), str(canonical(root)), name, str(canonical(out)), lean_path]


def destination(r, root, out):
    target = canonical(out)
    require(not target.exists() and not target.is_relative_to(root)
            and not target.is_relative_to(r.ROOT), f"invalid replay output {target}")
    return target


def base(r, lean_path):
    require(lean_path and lean_path.strip() == lean_path and "\n" not in lean_path,
            "missing or multiline Lake path")
    return dict(schema=1, mode="cases", complete=False, failures=[], seconds=240, rss_mib=0, threads=1,
                lean_path=lean_path, toolchain=(r.ROOT / "lean-toolchain").read_text().strip(),
                script_sha256=SCRIPT, inspector_sha256=INSPECTOR)


def worker(root, name, out, lean_path):
    """Equivalent to frozen cases --case NAME with the sealed environment() result."""
    r = frozen(Path.cwd())
    root = canonical(root)
    out = destination(r, root, out)
    require(name, "empty replay selector")
    out.mkdir(parents=True)
    start = monotonic()
    report = base(r, lean_path)
    args = Namespace(run=root, out=out, case=name, seconds=report["seconds"], rss_mib=report["rss_mib"])
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env.update(LEAN_NUM_THREADS="1", LEAN_PATH=lean_path)
    try:
        r.cases(args, env, report)
    except Exception as exc:
        report["failures"].append(str(exc))
        raise
    finally:
        report["wall_s"] = monotonic() - start
        r.write(out / "summary.json", report)
    print(out / "summary.json", flush=True)
    require(not report["failures"], "failed frozen case replay")


def elapsed(seconds):
    require(type(seconds) in (int, float) and math.isfinite(seconds) and seconds >= 0, "bad replay duration")
    return seconds


def contents(folder, names):
    files = {"summary.json", *(f"{n}.{k}.log" for n in names for k in ("inventory", "kernel"))}
    require({f.name for f in folder.iterdir()} == files and all(
        (folder / f).is_file() and not (folder / f).is_symlink() for f in files),
        f"incomplete or foreign replay evidence {folder}")


class Reader:
    """One read of the sealed full campaign plan per validation pass. No saved cache."""
    def __init__(self, src, root, lean_path):
        self.r, self.root = frozen(src), canonical(root)
        header, plan = self.r.case_plan(self.root)
        self.expected = dict(base(self.r, lean_path), **header)
        self.plan = {job["directory"]: job for job in plan}
        self.names = list(self.plan)
        require(len(self.names) == len(plan), "duplicate replay selectors")

    def report(self, rows, wall_s):
        seen = {m for row in rows for m in row["external"]}
        return dict(self.expected, rows=rows, selected=len(rows), passed=len(rows),
                    complete=len(rows) == len(self.plan), wall_s=elapsed(wall_s),
                    module_count=sum(len(row["modules"]) for row in rows), case_imports=sorted(seen))

    def checked(self, name, out):
        """Partial summaries are not valid inputs to frozen validated(). Reconcile one instead."""
        r, out = self.r, canonical(out)
        require(name in self.plan, "unknown replay case")
        contents(out, [name])
        data = r.read(out / "summary.json")
        job = self.plan[name]
        inputs = r.files(self.root, job, self.expected["kind"])
        mods = inputs["modules"]
        first, second = data["rows"][0]["stages"]

        def inspect(label, step, argv):
            path = out / f"{name}.{label}.log"
            peak = step["peak_kib"]
            require(type(peak) is int and peak >= 0, "bad replay peak")
            same(step, dict(log=path.name, log_sha256=r.digest(path), command=argv, status=0,
                            peak_kib=peak, wall_s=elapsed(step["wall_s"])), f"{name} {label}")
            return path.read_text().splitlines()

        lines = inspect("inventory", first, ["lean", "--run", str(r.INSPECTOR), *mods])
        require(lines and len(lines[0].split("\t")) == 4, "missing replay inventory")
        scratch = Path(lines[0].split("\t")[1]).parent
        require(scratch.parent == out and scratch.name.startswith("tmp"), "inventory from another job")
        graph, imports = r.inventory(lines, scratch, mods)
        r.replay_outputs(inspect("kernel", second, ["leanchecker", "-v", *mods]), mods)
        row = dict(job, **inputs, status="pass", graph=graph, external=imports, stages=[first, second])
        same(data, self.report([row], data["wall_s"]), name)
        require(data["wall_s"] >= first["wall_s"] + second["wall_s"], "short replay duration")
        return row

    def collect(self, parts, wall_s):
        require(set(parts) == set(self.plan), "case replay denominator changed")
        return self.report([self.checked(n, parts[n]) for n in self.names], wall_s)


def checked(src, root, name, out, lean_path):
    return Reader(src, root, lean_path).checked(name, out)


def merge(src, root, parts, out, wall_s, lean_path):
    """Single coordinator publishes a new frozen-layout report in plan order."""
    reader = Reader(src, root, lean_path)
    target = destination(reader.r, reader.root, out)
    report = reader.collect(parts, wall_s)
    with TemporaryDirectory(dir=target.parent) as tmp:
        staging = Path(tmp)
        for row in report["rows"]:
            for step in row["stages"]:
                log = step["log"]
                copyfile(Path(parts[row["directory"]]) / log, staging / log)
        reader.r.write(staging / "summary.json", report)
        same(reader.r.validated(staging), report, "frozen reader")
        require(not target.exists(), "replay output collision")
        staging.rename(target)
    return report


def validate(src, root, parts, out, wall_s, lean_path):
    reader = Reader(src, root, lean_path)
    out = canonical(out)
    contents(out, reader.names)
    expected = reader.collect(parts, wall_s)
    same(reader.r.read(out / "summary.json"), expected, "normalized summary")
    return reader.r.validated(out)


if __name__ == "__main__":
    worker(*sys.argv[1:])
