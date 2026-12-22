"""Inspect installed trusted worker objects, without elaborating the proof sources again."""
from argparse import ArgumentParser
from pathlib import Path
from time import monotonic_ns
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from framework_measure import check, digest, read, write

DIRECTORY = ROOT / "tests/framework/invoke"
PREFIX = "tests.framework.invoke."
JOBS = {
    "award": ([], ["Award"]),
    "erase": ([], ["Erase"]),
    "queue": (["CircularView"], ["Queue", "InstallQueue"]),
    "unique": (["PointerView"], ["Unique", "InstallUnique"]),
    "combined": (["Region", "PairScope", "Cursor", "Compose"], ["Combined", "InstallCombined"]),
}
ARMS = ("invoke", "explicit")


def scope_mode():
    return JOBS["combined"][1][0] == "ScopeCombined"


def select_scope():
    # Only the combined workers change. Historical probes default to the original roster.
    JOBS["combined"] = (JOBS["combined"][0], ["ScopeCombined", "InstallScopeCombined"])


def pinned_lean():
    version = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    return Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains" / version / "bin/lean"


def layout(jobs):
    names = [dict(id=name, support=s, proof=w, audit="Audit" + w[0]) for name, (s, w) in JOBS.items()]
    manifest = DIRECTORY / "active" if scope_mode() else DIRECTORY
    check(read(manifest / "jobs.json") == names, "changed invoke job selection or role")
    check(len(jobs) == len(names), "expected five output directories in jobs.json order")
    result = {n: Path(path).resolve(strict=True) for n, path in zip(JOBS, jobs, strict=True)}
    check(len(set(result.values())) == len(names), "duplicate input")
    return result


def workers(jobs):
    for job, directory in jobs.items():
        for arm in ARMS:
            root = directory / arm
            for worker in JOBS[job][1]:
                mod = PREFIX + worker
                opts = read(root / (mod + ".json"))
                base = root / mod.replace(".", "/")
                check(opts["cmd"] == "lean" and opts["exit"] == 0 and
                      opts["args"] == ["-j1", "-R", str(root), "-o", str(base) + ".olean", str(base) + ".lean"],
                      f"unexpected job command {mod}")
                search = dict(opts["env"])["LEAN_PATH"]
                check(opts["env"] == [["LEAN_NUM_THREADS", "1"], ["LEAN_PATH", search],
                                      ["THESEUS_INVOKE_EXPORT", str(int(arm == "invoke"))]],
                      f"unexpected worker environment {mod}")
                dirs = search.split(os.pathsep)
                check(dirs[0] == str(root) and all(Path(d).is_absolute() for d in dirs),
                      f"indirect or relative import path {mod}")
                for d in dirs[1:]:
                    check(not (Path(d) / "tests/framework/invoke").exists(), "unexpected second worker package")
                yield f"{arm}-{worker}", mod, search


def module_command(mod):
    return ("import " + mod + "\n" + (HERE / "Probe.lean").read_text()).encode()


def capture(out, name, search, module):
    # Use the actual job visibility and no producer working directory on the path.
    args = [str(pinned_lean()), "-j1"]
    if module:
        src = module_command(module)
        args += ["--stdin"]
    else:
        src = (HERE / "RegistrationProbe.lean").read_bytes()
        args += ["-R", str(HERE), "-o", str(out / "RegistrationProbe.olean"),
                 str(HERE / "RegistrationProbe.lean")]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=search, THESEUS_INVOKE_EXPORT="0")
    (out / (name + ".lean")).write_bytes(src)
    start = monotonic_ns()
    result = subprocess.run(args, input=src if module else None, env=env, cwd=out,
                            capture_output=True, timeout=120)
    elapsed = monotonic_ns() - start
    stdout = out / (name + ".jsonl")
    stdout.write_bytes(result.stdout)
    (out / (name + ".stderr")).write_bytes(result.stderr)
    write(out / (name + ".json"), dict(args=args, cwd=str(out), LEAN_PATH=search,
          source=digest(out / (name + ".lean")), elapsedNs=elapsed, exit=result.returncode,
          compiler=digest(pinned_lean()), output=digest(stdout)))
    check(result.returncode == 0 and not result.stderr, f"probe failure, inspect {out}/{name}.jsonl")
    print(name, len(result.stdout.splitlines()), "records", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("jobs", nargs=5)
    parser.add_argument("--scope", action="store_true")
    args = parser.parse_args()
    if args.scope:
        select_scope()
    jobs = layout(args.jobs)
    batch = list(workers(jobs))
    out = args.out.resolve()
    check(not any(out.is_relative_to(p) for p in jobs.values()), "use separate output")
    out.mkdir()
    write(out / "jobs.json", {k: str(p) for k, p in jobs.items()})
    for name, mod, search in batch:
        capture(out, name, search, mod)
    search = str(out) + os.pathsep + batch[0][2]
    capture(out, "fixture", search, None)
    capture(out, "control", search, "RegistrationProbe")


if __name__ == "__main__":
    main()
