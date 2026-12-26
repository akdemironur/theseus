"""Discover, check and independently replay invariants on imported C++ loops."""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from invariant import run as project


def discover(work, target, leave_open):
    binary = target == "binary"
    source = here / "binary" if binary else here
    problem = "search" if binary else "scan"
    proof, lock = (project.prepare(work, "binary", "lower_bound", "manual", source / "Model.lean")
                   if binary else project.prepare(work))
    # Withhold the proof of the candidate, symbolic analysis and result.
    body, marker, _ = (source / "Proof.lean").read_text().partition("-- Generalization")
    if not marker:
        raise ValueError("Missing boundary in the example")
    draft = body.replace("import Summary", "import Model") + """
theorem result : Claim program := by
  refine viaInvariant learned learned.safe ?_
  cpp_inspect

end App
"""
    proof.write_text(draft)
    (work / "open.lean").write_text(draft)
    response = project.request(work, "open", "open", "goals")
    goal, = response["goals"]
    assert goal["target"] == f"Valid {problem} learned" and goal["state"] == "focused"
    assert goal["details"]["role"] == "invariant" and not goal["refutations"]
    print(f"Open goal  {goal['target']}", flush=True)
    views = [p for p in response["proposals"] if p["kind"] == "view"]
    assert len(views) == (2 if binary else 1)
    for v in views:
        assert v["status"] == "insufficient_view" and v["pairTheorem"] == v["theorem"] + ".pair"
        pair, = v["separateOneOf"]
        (x, a), (y, b) = pair["left"], pair["right"]
        assert a == b and x != y
        print(f"  {v['candidate']} cannot distinguish these heads at {a}.")
        print(f"  {v['pairTheorem']} requires accepting {x['data']} and rejecting {y['data']}.")
    searches = [p for p in response["proposals"] if p["kind"] == "invariant_search"]
    learned, = (p for p in searches if p["candidate"] == "learned")
    assert learned["status"] == "candidate" and learned["lowerBound"] == "App.learned.lower"
    assert set(learned["conjuncts"]) == ({"lo ≤ answer", "answer ≤ hi"} if binary
                                          else {"count = matches(take i)"})
    for step in learned["refinements"]:
        prior = " ∧ ".join([learned["requires"], *step["refuted"]])
        case = f"{step['input']['data']} at {step['head']}"
        if step["phase"] == "step":
            case += f" → {step['next']}"
        print(f"  {step['phase']} rules out {prior} on {case}.")
    print(f"  Built the comparison table on {learned['tabulated']} rows, "
          f"checked the proposal on all {learned['samples']}.")
    print("  Proposed", " ∧ ".join([learned["requires"], *learned["conjuncts"]]))
    print("  Rows", learned["teachingRows"], "rule out all shorter conjunctions.", flush=True)
    if not binary:
        plain, widened = (p for p in searches if p["candidate"] == "residual")
        assert plain["status"] == "no_candidate" and plain["theorem"] == "App.residual.impossible"
        assert plain["lessons"][-1]["phase"] == "exit"
        assert widened["grammar"] == "with_sums" and widened["status"] == "candidate"
        assert widened["conjuncts"] == ["total = count + unread"]
        print("  Without a prefix, no conjunction comparing count, total and unread works.")
        print("  Adding sums gives", widened["conjuncts"][0], flush=True)
        queries, = (p for p in response["proposals"] if p["kind"] == "query_bound")
        assert queries["theorem"] == "App.cost" and queries["minimumReads"] == 3
        assert queries["mustHit"] == [[i, j] for i in range(3) for j in range(3, 6)]
        print(f"  On {queries['input']['data']} after 3 steps, switching a 7 with a 4 "
              "keeps the total but changes the prefix.")
        print("  Any valid invariant using the locals, total and individual match flags "
              "must inspect at least 3 flags here.", flush=True)
    project.replay_diagnosis(work, proof, """
run_cmd do
  for n in [`App.result, `App.laws, `App.position_eq, `App.cheaper, `App.cheaper_valid] do
    if (← Lean.getEnv).contains n then throwError "premature proof dependency {n}"
#print axioms learned.lower
""")
    # Check a live agent suggestion, without applying or saving it.
    transcript = project.run(work, project.cli, "session",
                             stdin='{"op":"suggest","compact":false}\n{"op":"close"}\n')
    (work / "session.jsonl").write_text(transcript)
    suggestions, close = map(json.loads, transcript.splitlines())
    assert close["status"] == "closed" and proof.read_text() == draft
    assert suggestions["rewrites"] == [learned["rewrite"]]
    assert "App.learned.spec" == learned["rewrite"]["name"]
    step, = (t for t in suggestions["alternatives"] if t["tactic"] == "constructor")
    assert step["accepted"] and len(step["premises"]) == 3, step
    print("  Checked next step  constructor opens entry, preservation and exit.", flush=True)
    if leave_open:
        return
    if not binary:
        shutil.copy(source / "Summary.lean", proof.parent)
    shutil.copy(source / "Proof.lean", proof)
    reply = project.request(work, "replay", "verified", "replay", "--expect-lock", lock)
    modules = ["Imported", "Spec", "Model"] + ([] if binary else ["Summary"]) + ["Proof", "TerminalAudit"]
    assert reply["lock"] == lock and reply["replayed"] == modules
    assert "App.learned" in reply["audit"][0] and "App.laws" in reply["audit"][0]
    print("Verified", reply["theorem"], "using the proposed definition.", flush=True)
    if not binary:
        print("  App.tight checks the matching 3-read strategy. At any length it reads "
              "at most the shorter side of the cut.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", choices=["count", "binary"], default="count")
    parser.add_argument("--out", type=Path, help="new output directory")
    parser.add_argument("--open", action="store_true", help="leave the universal validity proof open")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True)
    work = (args.out or Path(tempfile.mkdtemp(prefix="theseus-discovery-"))).resolve()
    print("Project and reports", work, flush=True)
    discover(work, args.target, args.open)
