"""Rebuild CMake examples in a new directory and check both sides of each claim."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

PILOTS = Path(__file__).resolve().parent
ROOT = PILOTS.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from spec import expand

# Translation unit, selected overload and one deliberate source edit per pilot.
CASES = {
    "lower_bound": ("search.cpp", "lower_bound(const int *, int, int)",
                    "data[mid] < key", "data[mid] <= key"),
    "release": ("release.cpp", "UniqueInt::release()", "int* result = ptr;",
                "int* result = ptr;\n    delete ptr;"),
    "reverse": ("reverse.cpp", "reverse(int *, int)", "int lo = 0;", "a[n] = 0;\n    int lo = 0;"),
    "dutch_flag": ("flag.cpp", "dutch_flag(int *, int)", "    while (mid < hi) {",
                   "    while (mid < hi) { a[mid] = 0; ++mid; } return;\n    while (mid < hi) {"),
    "buffers": ("copy.cpp", "copy(int *, const int *, int)", "dst[n]", "dst[n+1]"),
    "overlap": ("move_range.cpp", "move_range(int *, int, int, int)", "if (dst < src)", "if (0 < n)"),
}


def run(*args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, timeout=420, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(f"{args} in {cwd}\n{p.stdout[:4500]}{p.stderr[:1500]}")
    return p.stdout


def prepare(name, folder, mutant=False):
    tu, _, old, new = CASES[name]
    project = {"lower_bound": "terminal/search", "dutch_flag": "terminal/tasks/flag"}.get(name)
    base = ROOT / "examples" / project if project else PILOTS / name
    app = folder / "pilots" / name
    app.mkdir(parents=True)
    for file in ("CMakeLists.txt", tu):
        shutil.copyfile(base / file, app / file)
    edited = app / tu
    if name == "release":
        edited = folder / "library/unique_int.hpp"
        edited.parent.mkdir()
        shutil.copyfile(ROOT / "examples/library/unique_int.hpp", edited)
    if mutant:
        text = edited.read_text()
        if text.count(old) != 1:
            raise ValueError(f"Expected one occurrence of {old!r} in {edited}")
        edited.write_text(text.replace(old, new))
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    run("cmake", "-S", ".", "-B", "build", "-G", "Ninja",
        f"-DCMAKE_CXX_COMPILER={compiler}", "-DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY",
        "-DCMAKE_CXX_FLAGS=--target=x86_64-pc-linux-gnu", cwd=app)
    # Compile this TU only, including on hosts unable to link a Linux executable.
    target = {"lower_bound": "search", "dutch_flag": "flag"}.get(name, name)
    run("cmake", "--build", "build", "--target", f"CMakeFiles/{target}.dir/{tu}.o", cwd=app)
    return app


def spec_text(name):
    src = PILOTS / name
    template = src / "Spec.lean.in"
    return expand(template.read_text()) if template.exists() else (src / "Spec.lean").read_text()


class Project:
    def __init__(self, sdk, app, target):
        self.sdk, self.app, self.target = sdk, app, target
        self.case = app / "verification" / target

    def cli(self, *args):
        return json.loads(run(self.sdk / "bin/theseus", *args, "--target", self.target, "--json",
                              cwd=self.app))

    def select(self, tu, signature, *opts):
        self.cli("start", "--tu", tu, "--function", signature, *opts)

    def statement(self, name, mutant=False):
        spec = spec_text(name)
        if mutant:
            # Lock the exact negation separately. Keep the original requirement
            # verbatim apart from its name, including every premise.
            if spec.count("def Claim ") != 1:
                raise ValueError("Expected a single claim")
            spec = spec.replace("def Claim ", "def Requirement ")
            spec += "\ndef App.Claim (p : Theseus.Program) : Prop := ¬ App.Requirement p\n"
        elif (PILOTS / name / "tasks.json").exists():
            shutil.copyfile(PILOTS / name / "tasks.json", self.case / "tasks.json")
        (self.case / "Spec.lean").write_text(spec)

    def lock(self):
        locked = self.cli("lock")
        boundary = locked["boundary"]
        if boundary["profile"] != "semantic" or boundary["missing"] or boundary["outside"]:
            raise RuntimeError(boundary)
        return locked["lock"]

    def proofs(self, name, mutant=False):
        base = PILOTS / name
        if name == "release":
            shutil.copyfile(base / "Witness.lean", self.case / "Witness.lean")
        if mutant:
            proof = base / "Counterexample.lean"
            text = proof.read_text().replace("¬ Claim program", "¬ Requirement program")
            text += "\ntheorem App.result : App.Claim App.program := App.violation\n"
            (self.case / "Proof.lean").write_text(text)
        else:
            for file in ["SearchLoop.lean", "Ownership.lean", "Proof.lean", "TaskExchange.lean", "TaskPreserve.lean"]:
                if (base / file).exists():
                    shutil.copyfile(base / file, self.case / file)
            if (self.case / "tasks.json").exists():
                if self.cli("task", "compose")["status"] != "composed":
                    raise RuntimeError("Task composition failed")

    def lean(self, *args, cwd=None):
        env = dict(os.environ, LEAN_PATH=str(self.sdk / "lib/lean") + (os.pathsep + str(cwd) if cwd else ""),
                   ELAN_TOOLCHAIN=(self.sdk / "lean-toolchain").read_text().strip())
        return run("lean", *args, cwd=cwd or self.sdk, env=env)

    def verify(self, digest):
        r = self.cli("trust", "--expect-lock", digest)
        if r["status"] != "verified" or r["goals"] or r["obligations"] or r["lock"] != digest:
            raise RuntimeError(r["status"])
        return r["trust"]

    def independent(self, digest):
        return json.loads(self.lean("--run", "scripts/Trust.lean", self.case, digest))


def check(sdk, folder, name, mutant):
    side = "mutant" if mutant else "original"
    p = Project(sdk, prepare(name, folder / side, mutant), name)
    p.select(*CASES[name][:2])
    p.statement(name, mutant)
    digest = p.lock()
    p.proofs(name, mutant)
    live = p.verify(digest)
    independent = p.independent(digest)
    for key in ("statement", "translation", "proof", "replay"):
        if live[key] != independent[key]:
            raise RuntimeError(f"Independent replay differs on {key}")
    if independent["lock"] != digest or independent["replay"] != "empty-kernel":
        raise RuntimeError("Failed independent replay")
    result = "refuted" if mutant else "verified"
    print(f"{name} {side} {result} · semantic · empty-kernel · {digest}", flush=True)
    (folder / f"{side}.json").write_text(json.dumps(independent, indent=2) + "\n")
    if name == "release" and not mutant:
        reset = Project(sdk, p.app, "reset")
        reset.select("release.cpp", "UniqueInt::reset(int *)")
        for file in ["Spec", "Witness", "Reset"]:
            shutil.copyfile(PILOTS / name / f"{file}.lean", reset.case / f"{file}.lean")
        for file in ["Imported", "Spec", "Witness", "Reset"]:
            reset.lean("-DwarningAsError=true", "-DmaxRecDepth=8192", "-DmaxHeartbeats=25000000",
                       "-o", file + ".olean", file + ".lean", cwd=reset.case)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=[*CASES, "all"])
    parser.add_argument("output", type=Path, help="new directory for projects and regression locks")
    parser.add_argument("--sdk", type=Path, default=ROOT)
    args = parser.parse_args()
    args.output.mkdir(parents=True)
    for pilot in CASES if args.name == "all" else [args.name]:
        for bad in [False, True]:
            check(args.sdk.resolve(), args.output.resolve() / pilot, pilot, bad)
