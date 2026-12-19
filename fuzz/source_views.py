"""Opt-in Ephyra source/proof replay. See fuzz/SourceViews.md."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
from tempfile import mkdtemp
from time import monotonic
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from axiom_report import check_axioms

BIN = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "fuzz/target")).resolve() / "debug/examples"
VARIANTS = ("original", "callee", "update")


def digest(data):
    return sha256(data.encode()).hexdigest()


def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


class Case(NamedTuple):
    order: int
    scopes: int
    call: int
    style: int
    n: int

    def prediction(self, variant):
        if (variant not in VARIANTS or not all(0 <= i < bound for i, bound in
                zip(self, (4, 4, 3, 32, 79), strict=True))):
            raise ValueError(f"outside source_views domain: {self}, {variant}")
        # Independent mathematical observation, without consulting rendered text.
        answer = 3 * self.n + (9 if variant == "update" else 6)
        if not 0 <= answer <= 243:
            raise ValueError("invalid native observation")
        return dict(allowed=[answer], post=answer // 3, returned=2 * answer // 3)

    def source(self, variant):
        name = "modify" if variant == "callee" else "adjust"
        amount = 3 if variant == "update" else 2
        param, local, result = (s + str(self.style) for s in ("arg", "cell", "answer"))
        spaces = " " * (1 + self.style % 8)
        gap = "\n" * (1 + self.style // 8)
        fn = (f"inline int {name}(int& {param}) {{{gap}"
              f"{spaces}{param} = {param} + {amount};\n"
              f"{spaces}return {param} * 2;\n}}")
        overload = "inline int adjust(bool& enabled) { return enabled ? 1 : 0; }"
        other = "inline int identity(int item) { return item; }"
        decls = ((fn, overload, other), (overload, fn, other),
                 (other, fn, overload), (other, overload, fn))[self.order]
        header = f"#pragma once\n// style {self.style}\n" + gap.join(decls) + "\n"
        call = f"{name}({local})"
        invoke = (f"int {result} = {call};" if self.call != 1 else
                  f"int {result} = 0;\n{spaces}{result} = {call};")
        observe = (f"{spaces}{invoke}\n{spaces}if ({result} != 2 * {local}) return 251;\n"
                   f"{spaces}return {local} + {result};\n")
        if self.call == 2:
            observe = f"  if ({local} < 79) {{\n{observe}  }}\n  return 252;\n"
        if self.scopes & 2:
            observe = "  {\n" + observe + "  }\n"
        shadow = (f"  {{ int {local} = 90; ++{local}; if ({local} != 91) return 250; }}\n"
                  if self.scopes & 1 else "")
        client = (f'#include "adjust.hpp"{gap}int main() {{\n  int {local} = {self.n};\n'
                  f"{shadow}{observe}}}\n")
        return header, client

    def shape(self):
        tokens = re.findall(r"//[^\n]*|\w+|\S", "\n".join(self.source("original")))
        return " ".join("N" if t.isdigit() else "v" if t.isidentifier()
                        and t not in {"inline", "int", "bool", "if", "return"} else t
                        for t in tokens if not t.startswith("//"))

    def smaller(self):
        for other in stream("shrink", *self):
            if self[:3] != other[:3] or sum(other) >= sum(self):
                raise ValueError("invalid shrink step")
            yield other


EDGES = (Case(0, 0, 0, 0, 0), Case(1, 1, 1, 1, 1),
         Case(2, 2, 2, 14, 77), Case(3, 3, 0, 31, 78))


def stream(action, *args, **settings):
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    env.update({f"EPHYRA_{k}": str(v) for k, v in settings.items()})
    lines = subprocess.check_output([BIN / "source_views", action, *map(str, args)],
                                    cwd=ROOT, text=True, env=env, timeout=60).splitlines()
    return [Case(*map(int, line.split())) for line in lines]


def check_generator():
    stream("check")
    draws = stream("draw", SEED=376117, TESTS=256)
    if (len(draws) != 256 or len({c.source("original") for c in draws}) < 240
            or len({c.shape() for c in draws}) != 48
            or len({c[:3] for c in draws}) != 48):
        raise ValueError("missing draws, structure or declaration diversity")
    for i in (0, 1, 2, 3, 255):
        if stream("draw", REPLAY=f"376117:{i}", TESTS=0) != [draws[i]]:
            raise ValueError("unstable replay")
        c = draws[i]
        while next_case := next(c.smaller(), None):
            c = next_case
        if c[3:] != (0, 0):
            raise ValueError("incomplete reduction")
    cases = [*draws[:4], *EDGES]
    rows = [(c, c.source(v), c.prediction(v)) for c in cases for v in VARIANTS]
    frozen = digest(json.dumps(rows, sort_keys=True))
    if frozen != "1fddd8bffe24ecf176013393965e3f17f82af2d01708965570022b83d00395b2":
        raise ValueError("changed development inputs")
    return frozen


def run(folder, record, stage, *args, status=0, env=None):
    record["stage"] = stage
    cmd = list(map(str, args))
    start = monotonic()
    info = dict(cmd=cmd)
    record.setdefault("commands", {})[stage] = info
    try:
        proc = subprocess.run(cmd, cwd=folder, text=True, capture_output=True, env=env,
                              timeout=240)
        info.update(stdout=proc.stdout, stderr=proc.stderr, status=proc.returncode)
    finally:
        info["wall_s"] = monotonic() - start
    if proc.returncode != status:
        raise ValueError(f"{folder} {stage}: {proc.stdout[:1200]}{proc.stderr[:1200]}")
    return proc.stdout + proc.stderr


def translate(folder, record, prior, *, declarations=False):
    for path in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (folder / path).symlink_to(ROOT / path)
    cli = os.environ["THESEUS"]
    for src, mod, name, flags in (("adjust.hpp", "Library", "library", ["--library"]),
                                  ("case.cpp", "Program", "program", ["--link", "adjust.hpp"])):
        dst = folder / f"{mod}.lean"
        cmd = [cli, "import", src, dst.name, "--name", f"Views.{name}", *flags]
        if declarations:
            cmd.append("--declarations")
        if prior:
            # An existing translation cannot be reused even for a type-preserving edit.
            shutil.copyfile(prior / dst.name, dst)
        else:
            # Seed the stale copy with a comment-only change. Preserve binding and sites.
            header = folder / "adjust.hpp"
            original = header.read_text()
            header.write_text(original + "// older revision\n")
            try:
                run(folder, record, f"old-{mod}", *cmd, "--write")
            finally:
                header.write_text(original)
        previous = dst.read_bytes()
        log = run(folder, record, f"stale-{mod}", *cmd, status=1)
        if not log.startswith("Missing or stale translation ") or dst.read_bytes() != previous:
            raise ValueError(f"wrong stale rejection for {mod}")
        run(folder, record, f"write-{mod}", *cmd, "--write")
        saved = dst.read_text()
        run(folder, record, f"read-{mod}", *cmd)
        if (saved != dst.read_text() or record["header_sha256"] not in saved
                or (mod == "Program" and record["caller_sha256"] not in saved)):
            raise ValueError("missing input digest or changed import")
        record[f"{mod}_sha256"] = digest(saved)


def execute(folder, record, *, retry_nodes=None):
    cli = os.environ["THESEUS"]
    args = ["--link", "adjust.hpp", "case.cpp"]
    fixed = run(folder, record, "fixed", cli, *args)
    answer, = record["spec"]["allowed"]
    expected = f"ok {answer}\n"
    try:
        complete = run(folder, record, "all", cli, "--all", "--fuel", "2000",
                       "--nodes", "500000", *args)
    except ValueError:
        attempt = record["commands"]["all"]
        if (retry_nodes is None or attempt["status"] != 6 or attempt["stderr"]
                or attempt["stdout"] not in ("incomplete nodes\n", "incomplete nodes\n" + expected)):
            raise
        record["incomplete_nodes"] = 500000
        complete = run(folder, record, "retry-all", cli, "--all", "--fuel", "2000",
                       "--nodes", str(retry_nodes), *args)
    if fixed != expected or complete != "complete\n" + expected:
        raise ValueError("model observations disagree with prediction")
    record["complete"] = True
    native = run(folder, record, "native", BIN / "proofs", "native", "case.cpp")
    if native.splitlines() != [str(answer)] * 4:
        raise ValueError("native observations disagree with prediction")
    record["native"] = list(map(int, native.splitlines()))


# Only the native header translation and the public rules can supply this proof.
BODY = """import Theseus.Framework
import Library
open Theseus Theseus.Logic
namespace Views
theorem implementation {p : Program} (link : Header.Linked library p) (n : Int)
    (input : Fits n) (output : Fits ((n+2)*2)) :
    RefSpec p "adjust" n (n+2) ((n+2)*2) := by
  cpp_verify using link
end Views
"""


def evidence(variant, answer):
    # Elaborate only after the attempted body. Keep all concrete predictions here.
    text = """import Library
import Program
import Theseus.Library.Execution
import Theseus.Header
import Theseus.Logic.RefSpec
open Theseus Theseus.Logic
namespace Views
theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide
"""
    if variant == "callee":
        text += """theorem lookup :
    library.funcs.find? (·.name == refName "adjust") = none := rfl
"""
    else:
        text += """theorem lookup : ∃ id ss,
    library.funcs.find? (·.name == refName "adjust") =
    some ⟨refName "adjust",[⟨id,.int,true⟩],.int,.block ss,false⟩ := ⟨_,_,rfl⟩
"""
    text += f"""theorem witness : OutcomeOf program (.normal {answer}) :=
  Theseus.Library.Execution.witness 2000 (by decide +kernel)
"""
    if variant == "update":
        text += f"""theorem reject : ¬ VerifiedMain program (· = {answer-3}) (fun _ => False) := by
  intro wrong
  have h := wrong.only witness
  cases h
"""
    if variant == "original":
        text = "import Body\n" + text
        text += """theorem applied (n : Int) (input : Fits n) (output : Fits ((n+2)*2)) :
    RefSpec program "adjust" n (n+2) ((n+2)*2) := implementation linked n input output
"""
    return text + "end Views\n"


def audit(variant):
    # Use the project's transparent and opaque dependency walk in a fresh module.
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    text = "import Evidence\nimport Lean\nopen Lean Theseus Theseus.Logic\n" + traversal
    text += """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let h := (← getEnv).header
  let banned := [`Theseus.run, `Theseus.traverse, `Theseus.explore, `Theseus.Steps,
    `Theseus.RollbackTrace.record, `Theseus.AllocationTrace.record, `Theseus.CoreLife.ground,
    `Theseus.CoreLife.Accepted, `Theseus.Library, `Theseus.Trial, `Theseus.Applications, `Theseus.Fixture,
    `Theseus.Examples, `Theseus.Logic.restore, `Theseus.OutcomeOf, `Theseus.Reaches,
    `Theseus.RollbackTrace.Walk, `Theseus.Logic.adequacy, `Theseus.Logic.VerifiedMain]
  for mod in h.moduleNames, data in h.moduleData do
    if [`Body,`Library,`Program,`Evidence].contains mod then
      audit s!"all declarations of {mod}" (data.constants.toList.map (·.name))
        (if mod == `Evidence then [] else banned) []
  audit "link" [``Views.linked] banned [``Views.program,``Views.library,``Header.Linked]
  audit "witness" [``Views.witness] [`Views.applied,`Views.implementation,``VerifiedMain,
    ``Segment,``wp] [``Views.program,``initial_sound,``Theseus.run]
"""
    names = ["linked", "lookup", "witness"]
    if variant == "original":
        text += """
  importBarrier [`Body] ([`Program,`Evidence,`Theseus.Logic.Programs,`Theseus.Logic.ReferenceSteps,
    `Theseus.Logic.Tutorial,`Theseus.Logic.Results,`Theseus.Logic.Witnesses] ++
    h.moduleNames.toList.filter (fun m =>
      [`Theseus.Library,`Theseus.Trial,`Theseus.Applications].any (·.isPrefixOf m)))
  audit "body" [``Views.implementation] (``Views.program :: banned)
    [``Views.library,``Theseus.Framework.Definition.refSpec,
      ``RefSpec.prove,``Header.Linked.function,``point]
  audit "application" [``Views.applied] banned
    [``Views.implementation,``Views.linked,``Views.program,``Views.library]

example {p : Program} (link : Header.Linked Views.library p) (n : Int)
    (input : Fits n) (output : Fits ((n+2)*2)) :
    RefSpec p "adjust" n (n+2) ((n+2)*2) := Views.implementation link n input output
"""
        names += ["implementation", "applied"]
    if variant == "update":
        names.append("reject")
    return text + "\nnamespace Views\n" + "".join(
        f"#print axioms {name}\n" for name in names) + "end Views\n"


def lean(folder, record, mod, text=None, status=0):
    src = folder / f"{mod}.lean"
    if text is not None:
        src.write_text(text)
    dst = src.with_suffix(".olean")
    log = run(folder, record, mod, "lake", "env", "lean", "-j1", "-DmaxHeartbeats=25000000",
              "-R", folder, "-o", dst, src, env=dict(os.environ, LEAN_PATH=str(folder)),
              status=status)
    if not status:
        record["commands"][mod]["olean_bytes"] = dst.stat().st_size
    return log


def verify(folder, record):
    variant = record["variant"]
    lean(folder, record, "Library")
    # Recover the expected diagnostic from these source bytes independently.
    # Never put this coordinate into the body file or its proof context.
    site, = [f"adjust.hpp:{i}:{line.index('return arg')+8}"
             for i, line in enumerate((folder / "adjust.hpp").read_text().splitlines(), 1)
             if "return arg" in line]
    if f'atLoc := "{site}"' not in (folder / "Library.lean").read_text():
        raise ValueError("missing return expression site")
    record["return_site"] = site
    log = lean(folder, record, "Body", BODY, status=int(variant != "original"))
    if variant != "original":
        tokens = (["no matching definition", "adjust"] if variant == "callee"
                  else ["unsolved goals", site, "⊢ n + 3 = n + 2",
                        "⊢ Fits ((n + 3) * 2)", "⊢ (n + 3) * 2 = (n + 2) * 2"])
        if log.count("error:") != 1 or not all(t in log for t in tokens):
            raise ValueError(f"wrong rejection stage for {variant}: {log[:1200]}")
        record["rejection"] = "lookup" if variant == "callee" else "arithmetic"
    lean(folder, record, "Program")
    lean(folder, record, "Evidence", evidence(variant, record["spec"]["allowed"][0]))
    report = audit(variant)
    output = lean(folder, record, "Audit", report)
    record["axiom_reports"] = check_axioms(report, output, "Views")


def exercise(folder, case, point):
    for variant in VARIANTS:
        start = monotonic()
        path = folder / variant
        path.mkdir(parents=True)
        replay = (f"python3 fuzz/source_views.py --edge {point[5:]}" if point.startswith("edge-")
                  else f"EPHYRA_TESTS=0 EPHYRA_REPLAY={point} python3 fuzz/source_views.py")
        if folder.name.startswith("reduction-"):
            replay += " --shrink"
        record = dict(case=case._asdict(), point=point, replay=replay,
                      stage="prediction", variant=variant)
        try:
            spec = case.prediction(variant)
            header, caller = case.source(variant)
            record.update(header_sha256=digest(header), caller_sha256=digest(caller),
                          shape=case.shape(), spec=spec, body_sha256=digest(BODY))
            (path / "adjust.hpp").write_text(header)
            (path / "case.cpp").write_text(caller)
            write(path / "input.json", record)
            translate(path, record, None if variant == "original" else folder / "original")
            execute(path, record)
            verify(path, record)
            record["stage"] = "complete"
        except Exception as error:
            record["error"] = str(error)
            raise
        finally:
            record["wall_s"] = monotonic() - start
            write(path / "manifest.json", record)
    print(folder.name, point, case, "passed", flush=True)


def shrink(work, point, case):
    # Labeled synthetic failure. Re-run the positive proof, both targeted
    # rejections, independent witnesses and audits on each candidate.
    steps = [case]
    while smaller := next(case.smaller(), None):
        exercise(work / f"reduction-{len(steps)}", smaller, point)
        case = smaller
        steps.append(case)
    if case[3:] != (0, 0):
        raise ValueError("failed to reach the minimum input and style")
    write(work / "minimum.json", dict(point=point, kind="synthetic", variant="update",
                                      stage="arithmetic", cases=steps))


def plan(args):
    if args.edge is not None:
        return [(f"edge-{args.edge}", EDGES[args.edge])]
    settings = {k: os.environ["EPHYRA_" + k] for k in ("SEED", "TESTS", "REPLAY")
                if os.environ.get("EPHYRA_" + k)}
    labels = [f'{settings.get("SEED", 376117)}:{n}' for n in range(int(settings.get("TESTS", 4)))]
    if "REPLAY" in settings:
        labels.insert(0, settings["REPLAY"])
    cases = list(zip(labels, stream("draw", **settings), strict=True))
    if args.boundaries:
        cases.extend((f"edge-{i}", c) for i, c in enumerate(EDGES))
    return cases


def setup(work):
    cli = Path(os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus"))
    shutil.copy2(cli, work / "theseus")
    os.environ.update(THESEUS=str(work / "theseus"), LEAN_NUM_THREADS="1")
    os.environ.setdefault("CXX", "g++")
    os.environ.setdefault("CLANGXX", "clang++" if shutil.which("clang++") else "clang++-22")
    versions = {exe: subprocess.check_output([exe, "--version"], text=True, cwd=ROOT).splitlines()[0]
                for exe in ("lean", "rustc", "cargo", os.environ["CXX"], os.environ["CLANGXX"])}
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip() \
        if (ROOT / ".git").exists() else "archive"
    sources = [ROOT / p for p in ("fuzz/source_views.py", "fuzz/examples/source_views.rs",
               "fuzz/examples/proofs.rs", "fuzz/native.rs", "tests/LogicDependencies.lean",
               "scripts/axiom_report.py", "Theseus/Frontend/Import.lean", "Theseus/Declarations.lean",
               "Theseus/Framework.lean")]
    sources.extend((ROOT / "Theseus/Framework").rglob("*.lean"))
    versions.update(cli=sha256((work / "theseus").read_bytes()).hexdigest(), ephyra="0.0.1",
                    revision=revision, lean_threads=1, timeout_s=240,
                    flags=["-std=c++20 -O0", "-std=c++20 -O2"],
                    code={str(p.relative_to(ROOT)): digest(p.read_text()) for p in sources})
    write(work / "versions.json", versions)


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="only check generators and input freeze")
    mode.add_argument("--boundaries", action="store_true", help="append fixed edge cases")
    mode.add_argument("--edge", type=int, choices=range(len(EDGES)), help="one fixed edge alone")
    mode.add_argument("--shrink", action="store_true", help="minimize a replay's synthetic update")
    args = parser.parse_args()
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "source_views", "--example", "proofs"], cwd=ROOT, check=True)
    frozen = check_generator()
    if args.check:
        print("source_views generator, diversity, shrinker and replay passed")
        print("development inputs", frozen)
        return
    cases = plan(args)
    if not cases or (args.shrink and (len(cases) != 1 or not os.environ.get("EPHYRA_REPLAY"))):
        parser.error("need cases, --shrink requires a single replay with EPHYRA_TESTS=0")
    work = Path(mkdtemp(prefix="theseus-source-views-")).resolve()
    print(work, flush=True)
    setup(work)
    summary = dict(planned=cases, input_freeze=frozen, passed=[], failures={},
                   sources=len({c.source("original") for _, c in cases}),
                   shapes=len({c.shape() for _, c in cases}),
                   branches=len({(c.scopes & 1, c.call == 2) for _, c in cases}))
    write(work / "summary.json", summary)
    for i, (point, case) in enumerate(cases):
        key = f"case-{i}"
        try:
            exercise(work / key, case, point)
            summary["passed"].append(key)
        except Exception as error:
            summary["failures"][key] = str(error)
            print(key, point, error, file=sys.stderr)
        finally:
            summary["peak_child_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            write(work / "summary.json", summary)
    n = len(summary["passed"])
    rows = [json.loads(p.read_text()) for p in work.glob("case-*/*/manifest.json")]
    summary.update(complete_sets=sum(r.get("complete", False) for r in rows),
                   native_runs=sum(len(r.get("native", [])) for r in rows),
                   audited={v: sum(r["variant"] == v and r["stage"] == "complete" for r in rows)
                            for v in VARIANTS})
    write(work / "summary.json", summary)
    print(f'{n}/{len(cases)} triples passed, {summary["sources"]} source pairs, '
          f'{summary["shapes"]} shapes')
    if summary["failures"]:
        raise SystemExit(1)
    if args.shrink:
        shrink(work, *cases[0])


if __name__ == "__main__":
    main()
