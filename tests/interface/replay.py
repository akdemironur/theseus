"""Replay the rule calculus and unchanged C++ client claims from a fresh module root."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[1]
cli = repo / ".lake/build/bin/theseus"
env = dict(os.environ, ELAN_TOOLCHAIN=(repo / "lean-toolchain").read_text().strip(),
           LEAN_NUM_THREADS="1")
env.pop("LEAN_PATH", None)


def run(*cmd, cwd=repo):
    p = subprocess.run(cmd, cwd=cwd, text=True, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout[-3600:])
        p.check_returncode()
    return p.stdout.strip()


def replay(work, sources):
    env["LEAN_PATH"] = str(work) + os.pathsep + paths
    for name, path in sources.items():
        print("build", name, flush=True)
        source = path.read_text()
        (work / (name + ".lean")).write_text(source)
        run("lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean", cwd=work)
    if "Proof" in sources:
        audit = "import Proof\nexample : App.Claim App.program := App.result\n#print axioms App.result\n"
        (work / "Audit.lean").write_text(audit)
        report = run("lean", "-j1", "Audit.lean", cwd=work)
        if "sorryAx" in report or "'App.result' depends on axioms: " not in report:
            raise ValueError(report)
        print(report, flush=True)
    print(run("leanchecker", "-v", *sources, cwd=work), flush=True)


def task(name, source, modules, *flags):
    base = Path("examples/terminal/tasks") / name
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        translated = work / "Imported.lean"
        # Use the repository frontend on the original files. Only the
        # declaration selection below is additional to the import.
        env.pop("LEAN_PATH", None)
        run(cli, "import", base / source, translated, "--name", "App.program", *flags, "--write")
        if name == "flag":
            with translated.open("a") as f:
                f.write('\ndef App.symbol := (App.program.funcs.head?.map (·.name)).getD ""\n')
                f.write('example : App.symbol.endsWith "dutch_flagPii" := by decide +kernel\n')
        files = {"Imported": translated, "Spec": repo / base / "Spec.lean"}
        files.update({m: repo / base / (m + ".lean") for m in modules})
        if name == "stamp":
            files["Weak"] = here / name / "Weak.lean"
        files.update(Tasks=here / name / "Tasks.lean", Proof=repo / base / "Proof.lean")
        replay(work, files)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--utf8", type=Path, help="directory containing the original scalar Imported, Spec, Lemmas and Proof")
    args = ap.parse_args()
    paths = run("lake", "env", "printenv", "LEAN_PATH")
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), {m: here / (m + ".lean")
                          for m in ("Foundations", "Memory", "Execution", "Calculus", "Cuts",
                                    "Induction", "View", "Learn", "Queries", "Refutations")})
    task("stamp", "main.cpp", ["TaskRepresentation", "TaskStore", "TaskProvider"],
         "--link", "examples/terminal/tasks/stamp/stamp.hpp", "--include", "examples/terminal/tasks/stamp")
    task("flag", "flag.cpp", ["TaskRed", "TaskWhite", "TaskBlue"])
    if args.utf8:
        with tempfile.TemporaryDirectory() as tmp:
            modules = {m: args.utf8 / (m + ".lean") for m in ["Imported", "Spec", "Lemmas", "Proof"]}
            modules.update(Utf8=here / "utf8/Utf8.lean", Transfer=here / "utf8/Transfer.lean")
            replay(Path(tmp), modules)
