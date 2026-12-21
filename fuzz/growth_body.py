"""Opt-in Ephyra changed-header growth proof rebuild. See GrowthBody.md."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
import re
import subprocess
from tempfile import mkdtemp

from proof_campaign import BOUNDARIES, Case, stream, execute
from proof_mini import HEADER
from source_views import ROOT, setup, digest, write, run, check_axioms

TARGET = "Theseus.Applications.Growth.Body"
LIB = "Theseus.Library.Mini.Library"
BUILD = ROOT / ".lake/build/lib/lean"


def relative(mod, ext):
    return Path(*mod.split(".")).with_suffix("." + ext)


def source(mod):
    return (ROOT / relative(mod, "lean")).read_text()


def closure():
    """Visit the transitive Theseus dependencies in topological order."""
    files = {}
    dirty = set()

    def visit(mod):
        if mod in files:
            return
        data = source(mod)
        children = re.findall(r"^(?:public )?import (Theseus[.\w]*)", data, re.M)
        for dep in children:
            visit(dep)
        if mod == LIB or dirty.intersection(children):
            dirty.add(mod)
        files[mod] = data

    visit(TARGET)
    if TARGET not in dirty:
        raise ValueError("missing dependency on the header translation")
    return files, dirty


def render(shape, changed=False):
    data = (ROOT / HEADER).read_text()
    lo = data.index("  void copy_and_grow(")
    hi = data.index("\n  }\n\npublic:", lo)
    block = data[lo:hi]
    if changed:
        if block.count("i += 1;") != 1:
            raise ValueError("wrong increment shape")
        block = block.replace("i += 1;", "i += 2;")
    # Shift only the target method. Existing callee laws still assume
    # particular positions in their own methods.
    if shape % 2:
        block = block.replace(") tmp.append(*last);", ") { tmp.append(*last); }")
    block = re.sub(r"\b(k|tmp|i|self|last)\b", lambda m: f"{m[1]}_{shape}", block)
    block = block.replace("\n", "\n" + " " * (shape % 8 + 1))
    # A new unrelated declaration also changes the declaration digest.
    new = f"\ninline int marker{shape}() {{ return {shape}; }}\n"
    return data[:lo] + block + data[hi:] + new


def project_path():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=ROOT, text=True, env=env, timeout=60).strip()


def translate(folder, record, header, client):
    cli = os.environ["THESEUS"]
    old = (ROOT / HEADER).read_text()
    path = folder / HEADER
    path.parent.mkdir(exist_ok=True, parents=True)
    (folder / "case.cpp").write_text(client)
    record.update(header_sha256=digest(header), client_sha256=digest(client))
    for src, mod, name, flags in ((HEADER, LIB, "Theseus.Library.Mini.library", ["--library"]),
                                  ("case.cpp", "Program", "Probe.program", ["--link", HEADER])):
        dst = relative(mod, "lean")
        out = folder / dst
        out.parent.mkdir(exist_ok=True, parents=True)
        cmd = [cli, "import", src, dst, "--name", name, *flags]
        path.write_text(old)
        run(folder, record, f"old-{mod}", *cmd, "--write")
        previous = out.read_text()
        path.write_text(header)
        log = run(folder, record, f"stale-{mod}", *cmd, status=1)
        if not log.startswith("Missing or stale translation ") or out.read_text() != previous:
            raise ValueError(f"wrong stale rejection for {mod}")
        run(folder, record, f"write-{mod}", *cmd, "--write")
        saved = out.read_text()
        run(folder, record, f"read-{mod}", *cmd)
        if (out.read_text() != saved or digest(header) not in saved or digest(old) not in previous
                or (mod == "Program" and digest(client) not in saved)):
            raise ValueError(f"missing input digests or altered translation for {mod}")
        decl = r"-- Declarations SHA256 ([a-f0-9]{64})"
        before, = re.findall(decl, previous)
        after, = re.findall(decl, saved)
        if before == after or saved.split("def ", 1)[1] == previous.split("def ", 1)[1]:
            raise ValueError(f"stale declaration digest or embedded program for {mod}")
        record[mod] = dict(translation=digest(saved), old_declarations=before, declarations=after)


def rebuild(folder, record, changed):
    files, dirty = closure()
    record["sources"] = {m: digest(data) for m, data in files.items() if m != LIB}
    record["rebuilt"] = [m for m in files if m in dirty]
    env = os.environ.copy()
    base = project_path()
    external = [p for p in base.split(os.pathsep) if not (Path(p) / "Theseus").exists()]
    env["LEAN_PATH"] = os.pathsep.join([str(folder)] + external)
    (folder / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")
    for mod, data in files.items():
        src = folder / relative(mod, "lean")
        src.parent.mkdir(exist_ok=True, parents=True)
        if mod not in dirty:
            src.with_suffix(".olean").symlink_to(BUILD / relative(mod, "olean"))
        elif mod != LIB:
            src.write_text(data)

    def build(mod, status=0):
        return run(folder, record, mod + ".lean", "lean", "-j1", "-R", ".", "-o",
                   relative(mod, "olean"), relative(mod, "lean"), status=status, env=env)

    for mod in record["rebuilt"]:
        if changed and mod == "Theseus.Applications.Growth.Iteration":
            out = build(mod, status=1)
            if "Syntax.rhs" not in out or "Eval.lit" not in out:
                raise ValueError("missing rejection at changed increment")
            return
        if build(mod).strip():
            raise ValueError(f"unexpected diagnostics in {mod}")
    if changed:
        raise ValueError("negative control reached body")
    build("Program")
    data = audit()
    (folder / "Audit.lean").write_text(data)
    report = build("Audit")
    record["axioms"] = check_axioms(data, report, "Probe")


def trial(folder, case, changed=False):
    folder.mkdir()
    spec = case.spec()
    record = dict(case=asdict(case), spec=spec, changed=changed)
    try:
        translate(folder, record, render(case.shape, changed), case.render("source"))
        if not changed:
            record["stage"] = "execution"
            execute(folder, spec["allowed"], record, link=["--link", HEADER])
        rebuild(folder, record, changed)
        record["stage"] = "complete"
    finally:
        write(folder / "record.json", record)


def audit(*, forbid_shared=False):
    blocked = "``Applications.Rebuild.Scan.leaveFailure," if forbid_shared else ""
    original = (ROOT / "tests/LogicDependencies.lean").read_text()
    checks = original[original.index("private def dependencies"):original.index("/-- A public tactic")]
    return """import Theseus.Applications.Growth.Body
import Program
import Lean

namespace Probe
open Lean Theseus Theseus.Logic Theseus.Library.Mini

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Grow.Spec program concrete concretePlan Tracked.Members :=
  Applications.Rebuild.implementation linked

#print axioms linked
#print axioms verified
""" + checks + """
set_option maxHeartbeats 10000000
run_cmd Lean.Elab.Command.liftCoreM do
  let modules := (← getEnv).header.moduleNames.toList
  let prior := modules.filter fun m =>
    let name := m.toString
    (name.startsWith "Theseus.Library.Mini.Grow" && !name.startsWith "Theseus.Library.Mini.Growth" &&
      ![`Theseus.Library.Mini.GrowAPI,`Theseus.Library.Mini.GrowInput,`Theseus.Library.Mini.GrowModel].contains m) ||
    (name.startsWith "Theseus.Library.Mini.Copy" &&
      ![`Theseus.Library.Mini.CopyBudget,`Theseus.Library.Mini.CopyCredits].contains m) ||
    name.startsWith "Theseus.Library.Mini.Commit" || name.startsWith "Theseus.Library.Mini.Client"
  unless prior.isEmpty do throwError "unexpected prior modules {prior}"
  audit "Changed source body" [``verified]
    [""" + blocked + """``Theseus.run,``OutcomeOf,``Theseus.explore,``VerifiedMain]
    [``linked,``program,``library,``Applications.Rebuild.implementation,``Grow.Spec,
     ``Applications.Rebuild.Scan.refusal,``Applications.Rebuild.last_failed,
     ``Applications.Rebuild.Scan.leaveFailure,``Library.Mini.Append.failed,``Library.Mini.Append.denied,
     ``Framework.While.prove,``Framework.Retirement.normal,``Framework.Retirement.raised,
     ``Framework.settle,``Step]

end Probe
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--control", action="store_true", help="also require rejection of i += 2")
    parser.add_argument("--edge", type=int, choices=range(len(BOUNDARIES["mini"])),
                        help="run only the given mini boundary")
    args = parser.parse_args()
    if args.edge is None and "EPHYRA_TESTS" not in os.environ:
        parser.error("set EPHYRA_TESTS explicitly, e.g. 1 or 0 for replay only")
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "proofs"], cwd=ROOT, check=True)
    cases = (stream("draw", "mini") if args.edge is None else
             [Case("mini", *BOUNDARIES["mini"][args.edge])])
    if not cases:
        parser.error("no cases selected")
    work = Path(mkdtemp(prefix="theseus-growth-")).resolve()
    print(work, flush=True)
    setup(work)
    # The native importer checks its output in each isolated case directory.
    # Rebuild below removes project modules from this path before replay.
    os.environ["LEAN_PATH"] = project_path()
    summary = dict(edge=args.edge, control=args.control, driver=digest(Path(__file__).read_text()),
                   cases=[asdict(c) for c in cases], passed=[], failed={},
                   settings={k: v for k, v in os.environ.items() if k.startswith("EPHYRA_")})
    write(work / "summary.json", summary)
    for i, case in enumerate(cases):
        for mode in (["body", "increment"] if args.control else ["body"]):
            name = f"{i:04d}-{mode}"
            try:
                trial(work / name, case, mode == "increment")
                summary["passed"].append(name)
                print(name, "passed", case, flush=True)
            except Exception as e:
                summary["failed"][name] = str(e)
                print(name, "failed", case, str(e), flush=True)
            write(work / "summary.json", summary)
    if summary["failed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
