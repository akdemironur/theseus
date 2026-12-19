"""Reproduce the tutorial and the independent applications.

--clean builds from sources in an isolated directory. It reuses only
the pinned package checkouts, never their build products or the project's.
Run lake build first to populate .lake/packages.
"""
from argparse import ArgumentParser
from pathlib import Path
from shutil import copy2, copytree, ignore_patterns
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def clean_sources(root):
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "Main.lean", "Theseus.lean", "tests/LogicInterface.lean",
                 "examples/reference.cpp"):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        copy2(ROOT / name, root / name)
    for directory in ("Theseus", "scripts", ".lake/packages"):
        copytree(ROOT / directory, root / directory, symlinks=True,
                 ignore=ignore_patterns(".lake", "__pycache__"))


def reproduce(root, tmp):
    def check(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        run(cmd, cwd=root, check=True, **kwargs)

    def build(*modules):
        check("lake", "--no-cache", "build", *modules)

    def translate(src, dest, name, write=False):
        cmd = [executable, "scripts/logic_import.py", src, dest, "--name", name]
        if write:
            check(*cmd, "--write")
        check(*cmd)

    build("Theseus.Frontend", "Theseus.Logic")
    path = str(tmp / "Reference.lean")
    translate("examples/reference.cpp", path, "Demo.program", write=True)
    check("lake", "env", "lean", path)
    build("Theseus.Logic.Tutorial")
    check("lake", "env", "lean", "tests/LogicInterface.lean")
    for prefix, source in (("Theseus.Trial", "penalty.cpp"),
                           ("Theseus.Trial.Tariff", "meter.cpp"),
                           ("Theseus.Trial.Dial", "dial.cpp")):
        directory = prefix.replace(".", "/")
        translate(f"{directory}/{source}", f"{directory}/Program.lean", f"{prefix}.program")
        build(f"{prefix}.Client", f"{prefix}.Witness")
    build("Theseus.Logic.Results")
    check("lake", "env", "lean", "--stdin", text=True, input="""import Theseus.Logic.Tutorial
import Theseus.Logic.Results
import Theseus.Trial.Witness
import Theseus.Trial.Tariff.Witness
import Theseus.Trial.Dial.Witness
open Theseus.Logic
#check adequacy
#check Tutorial.verified
#print axioms Tutorial.verified
#check reference_exact
#print axioms Theseus.Trial.exact_result
#print axioms Theseus.Trial.Tariff.exact_result
#print axioms Theseus.Trial.Dial.exact_result
""")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--clean", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="theseus-tutorial-") as folder:
        tmp = Path(folder)
        project = ROOT
        if args.clean:
            project = tmp / "project"
            clean_sources(project)
        reproduce(project, tmp)
