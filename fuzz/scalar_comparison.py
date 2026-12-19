"""Opt-in public scalar proofs on the exact frozen Ephyra rows."""
from argparse import ArgumentParser
from dataclasses import asdict
from pathlib import Path
import os
import re
import subprocess
from tempfile import mkdtemp
from time import monotonic

from comparison_cases import frozen, spec_hash
from proof_campaign import ROOT, checked, execute, screen, translate
from source_views import check_axioms, digest, run, setup, write
from framework_measure import explicit_invocation

FAMILIES = ("reference", "branch", "framed", "loop")
NAMESPACE = "Campaign"


def intent(c):
    """Only the public specification. Shape and oracle are never proof inputs."""
    n, k = c.n, c.k
    if c.family == "branch":
        start = n + k % 3 - 1
        return ("0 ≤ x ∧ x ≤ 100", f"(if x < {n} then x + {k} else x - 1)", "* 2",
                f"(3 * (if ({start}:Int) < {n} then {start}+{k} else {start}-1))", start)
    if c.family in ("reference", "framed"):
        result = f"(2 * ({n}+{k}) - 1)" if c.family == "reference" else f"(3*{n} + 6*{k} - 2)"
        return (f"Fits x ∧ x + {k} ≤ 2147483647", f"(x+{k})", "- 1", result, n)
    raise ValueError(f"unsupported scalar contract {c.family}")


def module(imports, body):
    return "".join(f"import {name}\n" for name in imports) + f"""
open Theseus Theseus.Logic Theseus.Framework
namespace Campaign
{body}
end Campaign
"""


def scalar(c):
    domain, update, suffix, result, _ = intent(c)
    ref = f'RefSpec program "f" x {update} ({update} {suffix})'
    return {
        "Body": module(["Program", "Theseus.Framework.Reference"], f"""
theorem implementation (x : Int) (_domain : {domain}) :
    {ref} := by
  cpp_verify"""),
        "Caller": module(["Program", "Theseus.Framework.Client"], f"""
theorem caller (spec : ∀ x : Int, {domain} → {ref}) :
    VerifiedMain program (· = {result}) (fun _ => False) := by
  cpp_client"""),
    }


def counted(c):
    if c.family != "loop":
        raise ValueError("expected loop")
    return {
        "Increment": module(["Program", "Theseus.Framework.Reference"], """
theorem increment (n : Int) (_fit : Fits n) (_room : n < 2147483647) :
    RefSpec program "bump" n (n+1) (n+1) := by
  cpp_verify"""),
        "Body": module(["Program", "Theseus.Framework.CountedMode"], """
theorem implementation
    (callback : ∀ x : Int, Fits x → x < 2147483647 → RefSpec program "bump" x (x+1) (x+1))
    (n k : Int) (_fit : Fits n) (_positive : 0 ≤ k) (_bounded : k ≤ 2147483647)
    (_finish : Fits (n+k)) :
    Counted.Annotated program (countedName "bump_many") n k (n+k) (fun r => n+k-r) := by
  cpp_verify"""),
        "Caller": module(["Program", "Theseus.Framework.CountedMode"], f"""
theorem caller (spec : ManySpec program) :
    VerifiedMain program (· = ({c.n}+2*{c.k})) (fun _ => False) := by
  cpp_client"""),
    }


def facts(c):
    n, k = c.n, c.k
    if c.family == "loop":
        return module(["Program", "Theseus.Framework.CountedMode"], f"""
def Domain (n k : Int) : Prop :=
  Fits n ∧ 0 ≤ k ∧ k ≤ 2147483647 ∧ Fits (n+k) ∧ Fits (n+2*k)
def Inc : Prop := ∀ n, Fits n → n < 2147483647 → RefSpec program "bump" n (n+1) (n+1)
theorem admissible : Domain {n} {k} := by unfold Domain Fits; decide
theorem inhabited : ∃ n k, Domain n k := ⟨_, _, admissible⟩
theorem mainSource : LoopMainSyntax program "bump_many" {n} {k} := by cpp_check_counted_main
theorem loopSource : LoopSyntax program "bump_many" "bump" := by cpp_check_loop""")
    domain, update, suffix, _, start = intent(c)
    other = ""
    if c.family == "branch":
        other = f"""
theorem both_arms : (∃ x, Domain x ∧ x < {n}) ∧ (∃ x, Domain x ∧ ¬ x < {n}) :=
  ⟨⟨{n-1}, by unfold Domain; decide⟩, ⟨{n}, by unfold Domain; decide⟩⟩"""
    if c.family == "framed":
        other = f"""
theorem second : Domain {n+k} := by unfold Domain Fits; decide"""
    return module(["Program", "Theseus.Framework.Reference"], f"""
def Domain (x : Int) : Prop := {domain}
def update (x : Int) : Int := {update}
def Spec : Prop :=
  ∀ x : Int, Domain x → cpp_ref program "f" [x ↦ update x] returns update x {suffix}

theorem admissible : Domain {start} := by unfold Domain; cpp_range
theorem inhabited : ∃ x, Domain x := ⟨_, admissible⟩
{other}""")


def link(c):
    deps = ["Body", "Caller", "Facts"]
    if c.family == "loop":
        deps.append("Increment")
        answer = f"({c.n}+2*{c.k})"
        proof = "Linked.link (show Inc from increment) (show Inc → ManySpec program from implementation) caller"
    else:
        answer = intent(c)[3]
        proof = "Linked.close (Linked.empty.extend (fun _ => (show Spec from implementation))) (fun env => caller env.2)"
    return module(deps, f"""
theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  {proof}

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal z) => z = {answer}
    | .final (.terminated _) | .final (.fault _) => False := by
  cases s with
  | live => exact adequacy verified _ path
  | final o => cases o <;> exact adequacy verified _ path""")


def witness(c):
    answer, = c.spec()["allowed"]
    fuel = 500 if c.family == "loop" else 400
    normal = (ROOT / "fuzz/Normal.lean").read_text()
    return f"""import Program
import Theseus.Run
open Theseus
namespace Campaign
{normal}
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem witness : OutcomeOf program (.normal {answer}) :=
  initial_sound (fuel := {fuel}) (normal_eq (by decide +kernel))
end Campaign
"""


def audit(c, controls):
    answer, = c.spec()["allowed"]
    if c.family == "loop":
        exact = """example : Inc := increment
example : Inc → ManySpec program := implementation"""
        spec = "ManySpec program"
        extra = """
  audit "callback" [``Campaign.increment] (body :: caller :: ``VerifiedMain :: excluded)
    [p,``Framework.Definition.refSpec,``point]
  audit "counted" [body] (``Campaign.increment :: excluded)
    [``Framework.Counted.prove,``counted_loop_canonical,``wp_loop_head]
  audit "counted client" [caller] (``Framework.Counted.prove :: ``counted_loop_canonical :: excluded)
    [``Framework.Counted.call,``counted_main]
  audit "callback link" [``Campaign.verified] excluded [``Campaign.increment]"""
    else:
        exact, spec = "example : Spec := implementation", "Spec"
        extra = """
  audit "scalar selection" [body] excluded [``Framework.Definition.refSpec,``RefSpec.prove]
  audit "scalar client" [caller] excluded [``Source.Main,``RefSpec]"""
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    controls_text = "".join(f"\n-- launch control {name}\n{proof}" for name, proof in controls.items())
    claims = ["caller", "implementation", "admissible", "inhabited", "verified", "safe", "witness"]
    claims += {"branch": ["both_arms"], "framed": ["second"],
               "loop": ["increment", "mainSource", "loopSource"]}.get(c.family, [])
    claims += re.findall(r"^theorem (\w+)", controls_text, re.M)
    additions = f"""
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let imported := header.moduleNames.toList.filter fun m =>
    [`Theseus.Applications,`Theseus.Library,`Theseus.Trial].any (·.isPrefixOf m)
  let invalid := [`Theseus.Logic.LoopClient,`Theseus.Logic.LoopLink,
    `Theseus.Logic.Many,`Theseus.Logic.Programs,`Theseus.Logic.Bump,
    `Theseus.Logic.Witnesses,`Theseus.Logic.Link,`Client] ++ imported
  importBarrier [`Caller] ([`Body,`Facts,`Increment,`Witness,`Link] ++ invalid)
  importBarrier [`Body] ([`Caller,`Facts,`Increment,`Witness,`Link] ++ invalid)
  if header.moduleNames.contains `Increment then
    importBarrier [`Increment] ([`Body,`Caller,`Facts,`Witness,`Link] ++ invalid)
  importBarrier [`Link] (`Witness :: invalid)
  importBarrier [`Witness] [`Body,`Caller,`Increment,`Facts,`Link]
  let bounded := [`Theseus.Applications,`Theseus.Library,``Theseus.run,``Theseus.traverse,
    ``Theseus.explore,``Theseus.Steps,`Theseus.RollbackTrace.record,`Theseus.AllocationTrace.record,
    `Theseus.CoreLife.ground,`Theseus.CoreLife.Accepted,`Theseus.Fixture,`Theseus.Lifetime,
    `Theseus.Examples,`Theseus.Logic.restore,`Theseus.Logic.many_spec,`Theseus.Logic.many_client_at]
  let excluded := bounded ++ [``Reaches,``OutcomeOf,`Theseus.RollbackTrace.Walk,``adequacy]
  let body := ``Campaign.implementation
  let caller := ``Campaign.caller
  let p := ``Campaign.program
  for mod in header.moduleNames, data in header.moduleData do
    if [`Program,`Body,`Caller,`Increment,`Link,`Witness,`Facts].contains mod then
      let forbid := if mod == `Witness then [] else if mod == `Link then bounded else excluded
      audit s!"all declarations of {{mod}}" (data.constants.toList.map (·.name)) forbid []
  audit "implementation" [body] (caller :: ``VerifiedMain :: excluded) [p,``point]
  audit "open" [caller] (body :: `Campaign.increment :: excluded) [p,``Triple.use,``VerifiedMain]
  audit "link" [``Campaign.verified] excluded [p,caller,body,``Linked.close,``wp,``world]
  audit "adequacy" [``Campaign.safe] bounded [``Campaign.verified,``adequacy]
  audit "witness" [``Campaign.witness] [``VerifiedMain,``adequacy,``Triple,``Segment,
    ``Theseus.explore,``Theseus.traverse] [p,``initial_sound,``Theseus.run]
{extra}
namespace Campaign
{exact}
example : {spec} → VerifiedMain program (· = {answer}) (fun _ => False) := caller
example : VerifiedMain program (· = {answer}) (fun _ => False) := verified
example : OutcomeOf program (.normal {answer}) := witness
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
{controls_text}
""" + "".join(f"#print axioms {name}\n" for name in claims) + "end Campaign\n"
    screen(additions)
    return ("import Link\nimport Witness\nimport Theseus.Logic\nimport Lean\n"
            "open Lean Theseus Theseus.Logic\n" + traversal + additions)


def compile_module(folder, record, name, source, lean_path):
    record["stage"] = name
    if name != "Audit":
        screen(source)
    src = folder / f"{name}.lean"
    src.write_text(source)
    record.setdefault("modules", {})[name] = digest(source)
    path = os.pathsep.join((str(folder), lean_path))
    result = run(folder, record, name, "lean", "-j1", "-DmaxHeartbeats=4000000", "-DmaxRecDepth=32768",
                 "-R", folder, "-o", src.with_suffix(".olean"), src,
                 env=dict(os.environ, LEAN_PATH=path))
    if "warning:" in result or "warning(" in result:
        raise ValueError(f"warning in {name}: {result[:300]}")
    return result


def verify(folder, c, point, lean_path, negative):
    folder.mkdir()
    start = monotonic()
    record = dict(case=asdict(c), point=point, stage="prediction", controls=[], assisted_body=False,
                  automatic_client=False, automatic_body=False,
                  body_class="annotated" if c.family == "loop" else "specification-only")
    try:
        spec, source, structure = c.spec(), c.render("source"), c.structure()
        modules = counted(c) if c.family == "loop" else scalar(c)
        record.update(spec=spec, source_sha256=digest(source), spec_sha256=spec_hash(spec),
                      structure_sha256=digest(structure), client_sha256=digest(modules["Caller"]),
                      body_sha256=digest(modules["Body"]))
        write(folder / "input.json", record)
        (folder / "case.cpp").write_text(source)
        record["stage"] = "translation"
        stale = negative and c.family == "reference"
        program = translate(folder, stale)
        record["program_sha256"] = digest(program)
        if stale:
            record["controls"] += ["stale_source", "edited_id"]
        record["stage"] = "execution"
        execute(folder, spec["allowed"], record)
        compile_module(folder, record, "Program", program, lean_path)
        failures = []
        for name, text in modules.items():
            claim = {"Caller": "caller", "Increment": "increment", "Body": "implementation"}[name]
            kind = "client" if name == "Caller" else "body"
            if not explicit_invocation(text, claim, kind):
                raise ValueError(f"invalid {name} invocation")
            try:
                compile_module(folder, record, name, text, lean_path)
                record.setdefault("first", {})[claim] = True
            except (ValueError, subprocess.TimeoutExpired) as exc:
                record.setdefault("first", {})[claim] = False
                failures.append(str(exc))
        compile_module(folder, record, "Witness", witness(c), lean_path)
        if failures:
            record["stage"] = "unsupported or unresolved obligation"
            raise ValueError("\n".join(failures))
        compile_module(folder, record, "Facts", facts(c), lean_path)
        compile_module(folder, record, "Link", link(c), lean_path)
        controls = c.render("controls") if negative else {}
        checker = audit(c, controls)
        result = compile_module(folder, record, "Audit", checker, lean_path)
        record["audited"] = check_axioms(checker, result, NAMESPACE)
        record["controls"].extend(controls)
        record.update(stage="pass", automatic_client=True, automatic_body=True)
    except Exception as error:
        record["error"] = str(error)
    record["elapsed"] = monotonic() - start
    write(folder / "result.json", record)
    print(folder.name, point, record["stage"], record.get("error", "")[:450], flush=True)
    return record


def main():
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--frozen", action="store_true", help="all exact comparison rows")
    mode.add_argument("--draw", action="store_true", help="additional Ephyra seeds")
    cli.add_argument("--family", choices=FAMILIES, action="append")
    cli.add_argument("--point", help="single SEED:INDEX or edge-INDEX in frozen mode")
    args = cli.parse_args()
    if args.point and not args.frozen:
        cli.error("--point requires --frozen")
    families = args.family or FAMILIES
    if len(set(families)) != len(families):
        cli.error("duplicate families")
    work = Path(mkdtemp(prefix="theseus-scalar-comparison-")).resolve()
    print(work, flush=True)
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    setup(work)
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    tasks = []
    for family in families:
        if args.frozen:
            tasks.extend(frozen(family, args.point))
        else:
            from proof_campaign import draws
            tasks.extend((c, key) for _, key, c in draws(family))
    if not tasks:
        cli.error("empty plan")
    lean_path = checked("lake", "env", "printenv", "LEAN_PATH").strip()
    summary = dict(selection=vars(args), planned=[(asdict(c), key) for c, key in tasks],
                   source=digest(Path(__file__).read_text()),
                   settings={k: v for k, v in os.environ.items() if k.startswith("EPHYRA_")},
                   failures=[], passed=0)
    write(work / "summary.json", summary)
    for index, (case, key) in enumerate(tasks):
        controls = key.endswith(":0") or args.draw
        record = verify(work / f"{index:03d}-{case.family}", case, key, lean_path, controls)
        if "error" in record:
            summary["failures"].append((case.family, key, record["stage"]))
        else:
            summary["passed"] += 1
        write(work / "summary.json", summary)
    if summary["passed"] != len(tasks):
        raise SystemExit("Unresolved scalar comparison rows")


if __name__ == "__main__":
    main()
