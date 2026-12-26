"""Try three invariants on the same C++ contract before attempting its proof."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[3]
cli = root / "bin/theseus"
if not cli.exists():
    cli = root / ".lake/build/bin/theseus"


def run(work, *cmd, code=0, env=None, stdin=None):
    p = subprocess.run(cmd, cwd=work, text=True, capture_output=True, env=env, input=stdin)
    if p.returncode != code:
        raise SystemExit(f"{cmd} exited {p.returncode}\n{p.stderr}\n{p.stdout}")
    return p.stdout


def request(work, name, status, *args):
    raw = run(work, cli, *args, "--json", code=2 if status == "open" else 0)
    (work / f"{name}.json").write_text(raw)
    reply = json.loads(raw)
    if reply["status"] != status:
        raise SystemExit(raw)
    return reply


def prepare(work, target="count", function="count_equal", spec="count", model=here / "Model.lean",
            source=here.parent / "search.cpp"):
    shutil.copy(source, work / "search.cpp")
    shutil.copy(here.parent / "CMakeLists.txt", work)
    clang = os.environ.get("CXX") or shutil.which("clang++-22") or "clang++"
    run(work, "cmake", "-S", ".", "-B", "build", "-G", "Ninja", f"-DCMAKE_CXX_COMPILER={clang}")
    run(work, "cmake", "--build", "build", "-j2")
    request(work, "init", "initialized", "init")
    request(work, "inspect", "selected", "inspect", "--function",
            f"{function}(int const*, int, int)", "--target", target)
    request(work, "generate", "generated", "generate")
    project = work / "verification" / target
    shutil.copy(here.parent / spec / "Spec.lean", project)
    shutil.copy(model, project)
    lock = request(work, "lock", "locked", "lock")
    print("Locked", lock["signature"], lock["boundary"]["profile"], lock["lock"], flush=True)
    return project / "Proof.lean", lock["lock"]


def trial(work, proof, name, stop):
    # Withhold later definitions and the universal proof from Lean.
    source, marker, _ = (here / "Proof.lean").read_text().partition("\n" + stop)
    if not marker:
        raise ValueError(stop)
    safe = "(fun _ _ h => h)" if name == "bounds" else "(fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1)"
    draft = source + f"""
theorem result : Claim program := by
  refine viaInvariant {name} {safe} ?_
  cpp_inspect

end App
"""
    proof.write_text(draft)
    (work / f"{name}.lean").write_text(draft)
    reply = request(work, name, "open", "goals")
    goal, = reply["goals"]
    if goal["target"] != f"Valid scan {name}" or goal["state"] != "focused":
        raise ValueError(goal)
    row, = (p for p in reply["proposals"] if p.get("kind") == "invariant" and p["candidate"] == name)
    if row["status"] == "refuted":
        assert goal["refutations"] == [row["theorem"]]
        suggestions = json.loads(run(work, cli, "suggest", goal["id"], "--json"))
        assert suggestions["untried"] == [] and suggestions["counterexamples"] == [row]
    print(f"Open goal  {goal['target']}  {row['status']} ({row['samples']} heads supplied)", flush=True)
    return row


def replay_diagnosis(work, proof, checks):
    # Rebuild the diagnostic evidence without importing a solution.
    separate = work / "diagnosis"
    separate.mkdir()
    modules = ["Imported", "Spec", "Model"]
    for name in modules:
        shutil.copy(proof.parent / f"{name}.lean", separate)
    before, marker, _ = proof.read_text().partition("theorem result")
    if not marker:
        raise ValueError("Missing open theorem")
    (separate / "Diagnosis.lean").write_text(before + checks + "\nend App\n")
    paths = (str(root / "lib/lean") if cli.parent == root / "bin" else
             run(root, "lake", "env", "printenv", "LEAN_PATH").strip())
    env = dict(os.environ, ELAN_TOOLCHAIN=(root / "lean-toolchain").read_text().strip(),
               LEAN_PATH=str(separate) + os.pathsep + paths, LEAN_NUM_THREADS="1")
    modules.append("Diagnosis")
    log = "".join(run(separate, "lean", "-j1", "-DwarningAsError=true", "-o", f"{m}.olean", f"{m}.lean",
                      env=env) for m in modules)
    log += run(separate, "leanchecker", "-v", *modules, env=env)
    (separate / "replay.log").write_text(log)
    print("Replayed diagnosis independently before proving App.result.", flush=True)


def main(work, until):
    print("Project and reports", work, flush=True)
    proof, digest = prepare(work)
    weak = trial(work, proof, "bounds", "def exitOnly")
    assert weak["phase"] == "exit" and weak["input"] == {"data": [7, 4, 7], "key": 7, "expected": 2}
    assert weak["constraint"]["exclude"] == {"i": 3, "count": 0}
    q = weak["input"]
    print(f"  {weak['theorem']}  On {q['data']} with key {q['key']}, the bounds allow returning "
          f"{weak['constraint']['exclude']['count']}. The contract requires {q['expected']}.", flush=True)
    if until == "bounds":
        return

    patch = trial(work, proof, "exitOnly", "def prefixCount")
    edge = patch["constraint"]
    assert patch["phase"] == "step" and patch["input"] == weak["input"]
    assert edge["ifIncluded"] == edge["exclude"] == {"i": 2, "count": 0}
    assert edge["mustInclude"] == {"i": 3, "count": 1}
    assert edge["exclusionTheorem"] == "App.exitOnlyFails.exclude"
    print(f"  {patch['theorem']}  The last read takes {edge['ifIncluded']} to {edge['mustInclude']}. "
          f"Exclude {edge['exclude']} before the read.", flush=True)
    replay_diagnosis(work, proof, """
example : ¬ Valid scan bounds := boundsFail
example : ¬ Valid scan exitOnly := exitOnlyFails
run_cmd do
  for n in [`App.result, `App.prefixLaws, `App.prefixCount] do
    if (← Lean.getEnv).contains n then throwError "unexpected solution dependency {n}"
#print axioms distinguish
""")
    print("  App.distinguish requires accepting (i=2, count=1) and rejecting (i=2, count=0).", flush=True)
    if until == "exitOnly":
        return

    candidate = trial(work, proof, "prefixCount", "theorem prefixLaws")
    assert candidate["samples"] == 10 and candidate["status"] == "not_refuted" and "theorem" not in candidate
    if until == "prefixCount":
        return

    print("Proving the prefix count for all allowed inputs and replaying the C++ contract…", flush=True)
    shutil.copy(here / "Proof.lean", proof)
    result = request(work, "replay", "verified", "replay", "--expect-lock", digest)
    assert result["lock"] == digest and result["replayed"] == ["Imported", "Spec", "Model", "Proof", "TerminalAudit"]
    print(result["status"], result["theorem"], result["replayed"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new project directory (default: a fresh temporary directory)")
    parser.add_argument("--until", choices=["bounds", "exitOnly", "prefixCount", "replay"], default="replay",
                        help="stop with the named goal open, or finish the proof and replay")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True)
    main((args.out or Path(tempfile.mkdtemp(prefix="theseus-invariant-"))).resolve(), args.until)
