"""Reproduce the tutorial and the independent applications.

--clean builds from sources in an isolated directory. It reuses only
the pinned package checkouts, never their build products or the project's.
Run lake build first to populate .lake/packages.
"""
from argparse import ArgumentParser
from pathlib import Path
from shutil import copy2, copytree, ignore_patterns
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def clean_sources(root):
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "Main.lean", "Theseus.lean", "tests/LogicInterface.lean",
                 "examples/reference.cpp", "examples/library/award.hpp",
                 "examples/library/points.cpp", "examples/library/points_more.cpp"):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        copy2(ROOT / name, root / name)
    for directory in ("Theseus", ".lake/packages"):
        copytree(ROOT / directory, root / directory, symlinks=True,
                 ignore=ignore_patterns(".lake", "__pycache__"))


def reproduce(root, tmp):
    def check(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        return run(cmd, cwd=root, check=True, **kwargs)

    def build(*modules):
        check("lake", "--no-cache", "build", *modules)

    def translate(src, dest, name, write=False, flags=()):
        cmd = [".lake/build/bin/theseus", "import", src, dest, "--name", name, *flags]
        if write:
            check(*cmd, "--write")
        check(*cmd)

    build("theseus", "Theseus.Logic")
    path = str(tmp / "Reference.lean")
    translate("examples/reference.cpp", path, "Demo.program", write=True)
    check("lake", "env", "lean", path)
    # Lean expects each imported module to have an object already. A clean
    # tutorial must also build the extensions used by the interface tests.
    interface = "tests/LogicInterface.lean"
    imports = [line.split()[1] for line in (root / interface).read_text().splitlines()
               if line.startswith("import Theseus.")]
    if not imports:
        raise ValueError("missing tutorial imports")
    build(*imports, "Theseus.Logic.Tutorial")
    check("lake", "env", "lean", interface)
    # Check a fresh import and the committed translation independently.
    # Regeneration writes only to the temporary tutorial directory.
    header = "examples/library/award.hpp"
    for source, module, name, answer in (
        (header, "Library", "library", None),
        ("examples/library/points.cpp", "Program", "program", 42),
        ("examples/library/points_more.cpp", "More", "more", 72),
    ):
        target = f"Theseus/Library/Tutorial/{module}.lean"
        new = tmp / f"{module}.lean"
        decl = f"Theseus.Library.Tutorial.{name}"
        flags = ("--library",) if answer is None else ("--link", header)
        translate(source, str(new), decl, write=True, flags=flags)
        translate(source, target, decl, flags=flags)
        if new.read_bytes() != (root / target).read_bytes():
            raise ValueError(f"fresh import differs from {target}")
        if answer is not None:
            for args, prefix in [((), ""), (("--all",), "complete\n")]:
                observed = check(".lake/build/bin/theseus", *args, *flags, source,
                                 capture_output=True, text=True)
                if observed.stdout != f"{prefix}ok {answer}\n" or observed.stderr:
                    raise ValueError(f"unexpected tutorial result {observed!r}")
    build("Theseus.Library.Tutorial.Results")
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
import Theseus.Library.Tutorial.Results
open Theseus.Logic
#check adequacy
#check Tutorial.verified
#print axioms Tutorial.verified
#check reference_exact
#print axioms Theseus.Trial.exact_result
#print axioms Theseus.Trial.Tariff.exact_result
#print axioms Theseus.Trial.Dial.exact_result
#check Theseus.Library.Tutorial.implementation
#check Theseus.Library.Tutorial.caller
#check Theseus.Library.Tutorial.safe
#check Theseus.Library.Tutorial.more_safe
#print axioms Theseus.Library.Tutorial.exact_result
#print axioms Theseus.Library.Tutorial.more_exact_result
#print axioms Theseus.Library.Tutorial.reject_old_score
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
