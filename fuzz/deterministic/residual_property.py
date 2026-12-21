#!/usr/bin/env python3
"""One opt-in Ephyra branch probe. Generate one source, not a campaign."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from proof_campaign import BINARY, BOUNDARIES, Case, ROOT, screen
from proof_scalar import branch_body, caller_body, caller_input
from source_views import check_axioms, run, write

MODULES = ("Program", "ResidualProof", "Contract", "Body", "Caller", "Link", "Audit")
DIAGNOSTIC = "missing, ambiguous or unsupported site, or more than eight sites"
HEADER = """namespace Campaign
open Theseus Theseus.Logic Theseus.Framework.Residual
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def select(out, record, env, index):
    def stream(stage, *args):
        run(out, record, stage, out / "proofs", *args, env=env)
        raw = record["commands"][stage]["stdout"]
        return [Case("branch", *map(int, line.split())) for line in raw.splitlines()]

    def check(c):
        prediction = c.spec()
        x, = prediction["inputs"]
        require(0 <= x <= 100 and 0 <= prediction["allowed"][0] <= 255, "unsafe probe")
        return prediction

    cases = stream("draw", "draw", "branch")
    for c in cases:
        check(c)
    require(len(cases) == 32 and len({c.structure() for c in cases}) == 4 and
            len({c.render("source") for c in cases}) >= 16 and
            {c.k % 3 for c in cases} == {0, 1, 2}, "insufficient branch diversity")
    record["draws"] = list(map(asdict, cases))
    record["edges"] = [dict(case=asdict(c), spec=check(c)) for c in
                       [Case("branch", *row) for row in BOUNDARIES["branch"]]]
    original = cases[index]
    record.update(index=index, case=asdict(original), spec=check(original))

    # The locked shrinker preserves source shape and the side of the threshold.
    # Synthetic control predicts the old cell instead of the post-call value.
    candidate = max(cases, key=lambda c: c.k + c.n)
    trail = [asdict(candidate)]
    while True:
        expected = check(candidate)
        require(expected["allowed"] != [3 * expected["inputs"][0]], "lost stale-output fault")
        children = stream("shrink-" + str(len(trail)), "shrink", "branch",
                          candidate.shape, candidate.n, candidate.k)
        for child in children:
            check(child)
            require(child.shape == candidate.shape and child.k % 3 == candidate.k % 3,
                    "shrinking changed the branch")
        smaller = [c for c in children if c.k + c.n < candidate.k + candidate.n]
        if not smaller:
            break
        candidate = min(smaller, key=lambda c: (c.n + c.k, c.n))
        trail.append(asdict(candidate))
    require(len(trail) > 1, "shrinker did not reduce its input")
    record["syntheticShrink"] = trail
    return original


def contract(c):
    return "import Program\nimport ResidualProof\n" + HEADER + f"""
def Domain (x : Int) : Prop := 0 ≤ x ∧ x ≤ 100
def update (x : Int) := if x < {c.n} then x + {c.k} else x - 1
def Spec : Prop :=
  ∀ x : Int, Domain x → cpp_ref program "f" [x ↦ update x] returns update x * 2

theorem both : (∃ x, Domain x ∧ x < {c.n}) ∧ (∃ x, Domain x ∧ ¬ x < {c.n}) :=
  ⟨⟨{c.n - 1}, by unfold Domain; decide⟩, ⟨{c.n}, by unfold Domain; decide⟩⟩
end Campaign
"""


def role(c, name, bad=False):
    body = name == "Body"
    tag = name.lower()
    if body:
        source = '[⟨refName "f",0,[0],.branch⟩, ⟨refName "f",0,[1],.returning⟩]'
        wrong = source.replace(".branch", ".loop")
    else:
        source = '[⟨"main",1,[],.block⟩, ⟨"main",1,[2],.returning⟩]'
        wrong = source.replace(".block", ".branch")
    declaration = "import Contract\n" + HEADER + f"""
def {tag}Sites : List Site := {wrong if bad else source}
def {tag}Rows : List Row := cpp_residual% program {tag}Sites
"""
    if bad:
        return declaration + "end Campaign\n"
    declaration += f"""
theorem {tag}Built : specialize program {tag}Sites = some {tag}Rows := rfl

theorem {tag}Truncated : specialize program {tag}Sites ≠ some {tag}Rows.tail := by
  intro bad
  have impossible : 2 = 1 := (complete bad).2.1
  contradiction
"""
    if body:
        test = ("lt", "ge", "gt", "le")[c.shape]
        condition = (f"x < {c.n}", f"x ≥ {c.n}", f"{c.n} > x", f"{c.n} ≤ x")[c.shape]
        rule = f"""refine Probe.branch (P := {condition}) bodyBuilt rfl rfl rfl ?_ ?_ ?_
  · apply Source.Test.{test} ⟨rfl,rfl,rfl⟩
    all_goals cpp_read
  all_goals intro cond"""
        implementation = branch_body(c.shape, c.n).replace("cpp_if cond", rule)
        return declaration + f"""
theorem implementation : Spec := by
  unfold Spec update
{implementation}
end Campaign
"""
    x = caller_input("branch", c.n, c.k)
    caller = caller_body("branch", x).replace("cpp_main", "refine Probe.start callerBuilt rfl rfl rfl rfl ?_")
    return declaration + f"""
theorem admissible : Domain {x} := by unfold Domain; decide

theorem caller (spec : Spec) :
    VerifiedMain program (· = update {x} * 2 + update {x}) (fun _ => False) := by
{caller}
end Campaign
"""


def link(c):
    x = caller_input("branch", c.n, c.k)
    return "import Caller\nimport Body\n" + HEADER + f"""
theorem verified : VerifiedMain program (· = update {x} * 2 + update {x}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)
end Campaign
"""


def audit(answer):
    # Only the final, independent audit sees the concrete predicted result.
    return "import Link\nimport tests.framework.AuditParts\n" + HEADER + f"""
example : VerifiedMain program (· = {answer}) (fun _ => False) := verified
#print axioms implementation
#print axioms caller
#print axioms verified
#print axioms both
#print axioms bodyTruncated
#print axioms callerTruncated
end Campaign
""" + """
open Lean Theseus Tests Framework Framework.Residual Logic
set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let bad := [``Theseus.run,``Reaches,``OutcomeOf,``adequacy,``Source.Body.branch,
    ``Source.Main.begin,`Theseus.Applications,`ResidualCases]
  checkPass env [``Campaign.implementation] (``Campaign.caller :: bad)
    [``Campaign.bodyBuilt,``Campaign.bodyRows,``Probe.branch,``unfoldRow,``transition,
     ``RefSpec.prove,``Source.Body.next,``Source.Body.ret]
  checkPass env [``Campaign.caller] (``Campaign.implementation :: bad)
    [``Campaign.callerBuilt,``Campaign.callerRows,``Probe.start,``applyRow,``Source.Main.call,
     ``Source.Finish.ret]
  checkPass env [``Campaign.verified] bad [``Campaign.caller,``Campaign.implementation,``Linked.close]
  checkPass env [``Campaign.bodyRows,``Campaign.callerRows]
    [``specialize,``Campaign.program,``Revalidate.focus] [``Row.test,``Row.enter]
  checkParts env [`Program,`Contract,`ResidualProof,`Body,`Caller,`Link] bad
    [``Campaign.bodyTruncated,``Campaign.callerTruncated,``Campaign.both,``Campaign.verified]
"""


def compile_module(out, record, env, name, content, deps=(), *, negative=False):
    dest = out / name
    dest.mkdir()
    screen(content)
    src, obj = dest / (name + ".lean"), dest / (name + ".olean")
    src.write_text(content)
    path = os.pathsep.join([str(out / dep) for dep in deps] + [env["LEAN_PATH"]])
    record.setdefault("paths", {})[name] = path
    log = run(ROOT, record, name, "lean", "-j1", "-DmaxHeartbeats=25000000",
              "-R", dest, "-o", obj, src, status=int(negative), env=dict(env, LEAN_PATH=path))
    if negative:
        require(not obj.exists() and log.count("error:") == 1 and DIAGNOSTIC in log,
                f"wrong refusal for {name}")
    else:
        require(obj.is_file() and "warning:" not in log, f"unreviewed output for {name}")
        record.setdefault("objects", {})[name] = digest(obj)
    return log

def check_roles(out, record, env, case):
    for name in ("Body", "Caller"):
        compile_module(out, record, env, name, role(case, name), MODULES[:3])
        compile_module(out, record, env, "Bad" + name, role(case, name, bad=True), MODULES[:3], negative=True)
    compile_module(out, record, env, "Link", link(case), MODULES[:5])
    review = audit(record["spec"]["allowed"][0])
    log = compile_module(out, record, env, "Audit", review, MODULES[:6])
    record["axiom_reports"] = check_axioms(review, log, "Campaign")
    path = os.pathsep.join([str(out / mod) for mod in MODULES] + [env["LEAN_PATH"]])
    record["paths"]["kernel"] = path
    replay = run(ROOT, record, "kernel", "leanchecker", "-v", *MODULES, env=dict(env, LEAN_PATH=path))
    require(sorted(replay.splitlines()) == sorted("replaying " + name for name in MODULES),
            "kernel acknowledgement mismatch")


def probe(args, record):
    out = args.out
    for d in ("tmp", "regressions", "support", "input"):
        (out / d).mkdir()
    env = {k: os.environ[k] for k in ("HOME", "ELAN_HOME", "PATH") if k in os.environ}
    env.update(TMPDIR=str(out / "tmp"), EPHYRA_REGRESSIONS_DIR=str(out / "regressions"),
               EPHYRA_SEED=str(args.seed), EPHYRA_TESTS="32", LEAN_NUM_THREADS="1",
               CLANGXX=os.environ.get("CLANGXX", "/usr/bin/clang++-22"))
    for name, src in (("theseus", ROOT / ".lake/build/bin/theseus"), ("proofs", BINARY)):
        shutil.copy2(src, out / name)
        require(digest(out / name) == digest(src), f"changed binary {name}")
    env["THESEUS"] = str(out / "theseus")
    record.update(environment=env.copy(), seed=args.seed, generator="proofs draw branch",
                  timeout_s=240, local_heartbeats=4000000, command_heartbeats=25000000)
    private = out / "support"
    (private / "Theseus").symlink_to(args.support / "Theseus", target_is_directory=True)
    (private / "tests").symlink_to(args.audit / "tests", target_is_directory=True)
    sources = [HERE / "ResidualProof.lean", Path(__file__).resolve(), ROOT / "lean-toolchain",
               ROOT / "lake-manifest.json", out / "proofs", out / "theseus",
               ROOT / "scripts/axiom_report.py", ROOT / "Theseus/Frontend/Import.lean"]
    sources += [ROOT / "fuzz" / name for name in ("proof_campaign.py", "proof_scalar.py",
                "source_views.py", "Cargo.lock", "Cargo.toml", "examples/proofs.rs")]
    for name in ("Residual", "ResidualMode", "Revalidate"):
        sources.extend([ROOT / "Theseus/Framework" / (name + ".lean"),
                        private / "Theseus/Framework" / (name + ".olean")])
    for name in ("KernelDeps", "AuditModules", "AuditParts"):
        sources.extend([ROOT / "tests/framework" / (name + ".lean"),
                        private / "tests/framework" / (name + ".olean")])
    record["pins"] = {str(p): digest(p) for p in sources}
    case = select(out, record, env, args.index)
    libs = run(ROOT, record, "lean-path", "lake", "env", "printenv", "LEAN_PATH", env=env).strip()
    require(all(Path(d).is_absolute() for d in libs.split(os.pathsep)), "bad project search path")
    for key, exe in (("lean-version", "lean"), ("compiler-version", env["CLANGXX"])):
        run(ROOT, record, key, exe, "--version", env=env)
    env["LEAN_PATH"] = os.pathsep.join((str(private), libs))
    folder = out / "input"
    (folder / "case.cpp").write_text(case.render("source"))
    shutil.copyfile(ROOT / "lean-toolchain", folder / "lean-toolchain")
    (folder / "lakefile.toml").write_text('name = "checkedBranch"\n')
    command = [env["THESEUS"], "import", "case.cpp", "Program.lean", "--name", "Campaign.program"]
    run(folder, record, "write", *command, "--write", env=env)
    program = (folder / "Program.lean").read_text()
    run(folder, record, "read", *command, env=env)
    require(digest(folder / "case.cpp") in program and program == (folder / "Program.lean").read_text(),
            "stale source import")

    compile_module(out, record, env, "Program", program)
    compile_module(out, record, env, "ResidualProof", (HERE / "ResidualProof.lean").read_text())
    compile_module(out, record, env, "Contract", contract(case), MODULES[:2])
    check_roles(out, record, env, case)
    require(record["pins"] == {str(p): digest(p) for p in sources}, "inputs changed during run")
    record["source"] = digest(folder / "case.cpp")
    record["translation"] = digest(folder / "Program.lean")
    record["accepted"] = True


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=lambda p: Path(p).resolve())
    parser.add_argument("--support", type=lambda p: Path(p).resolve(), required=True,
                        help="trusted build root containing Theseus/Framework/ResidualMode.olean")
    parser.add_argument("--audit", type=lambda p: Path(p).resolve(), required=True,
                        help="trusted build root containing tests/framework/AuditParts.olean")
    parser.add_argument("--seed", type=int, default=8731209)
    parser.add_argument("--index", type=int, choices=range(32), default=0)
    args = parser.parse_args()
    require(0 <= args.seed < 2**64, "seed outside u64")
    require(all(path not in args.out.parents for path in (ROOT, args.support, args.audit)),
            "use a new external working directory")
    args.out.mkdir()
    record = dict(accepted=False, argv=sys.argv, cwd=str(Path.cwd()), property="residual-branch-v1")
    try:
        probe(args, record)
    finally:
        write(args.out / "record.json", record)
    print(json.dumps({k: record[k] for k in ("accepted", "seed", "index", "case", "axiom_reports")}))


if __name__ == "__main__":
    main()
