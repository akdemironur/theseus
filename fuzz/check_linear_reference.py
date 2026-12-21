"""Read the opt-in range receipts against the selected source, claims and module paths."""
from collections import Counter
from pathlib import Path
import json
import os
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import linear_reference as lib


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    return json.loads(path.read_bytes())


def check_case(path, stage, installed, point, case, row):
    require(row["point"] == point and row["case"] == case, "different draw")
    c = lib.campaign.Case(**case)
    source = c.render("source")
    program = (path / "Program.lean").read_text()
    require((path / "case.cpp").read_text() == source and row["source"] == lib.digest(source)
            and row["source"] in program and row["translation"] == lib.digest(program), "source association")
    require(row["spec"] == c.spec() and row["body_class"] == "assisted", "contract or class")
    answer, = c.spec()["allowed"]
    require(row["native"] == [answer] * 4 and row["fixed"] == f"ok {answer}\n"
            and row["search"] == "complete\nok " + str(answer) + "\n" and not row["diagnostics"]
            and row["search_status"] == 0 and not row["coalesced"], "execution discrepancy")
    expected = {"Program": program, **lib.plan(c)}
    hashes = {n: lib.digest(src) for n, src in expected.items()}
    require(row["modules"] == hashes and row["proposed"] == {n: hashes[n] for n in expected if n != "Program"},
            "generated module")
    cmds = row["commands"]
    require(set(cmds) == set(expected) | {"replay"} and set(row["paths"]) == set(expected)
            and all(d["status"] == 0 and d["wall_s"] > 0 for d in cmds.values()), "failed procedure")
    for name, text in expected.items():
        folder = path / name
        src, obj = folder / (name + ".lean"), folder / (name + ".olean")
        require(set(folder.iterdir()) == {src, obj} and src.read_text() == text and obj.stat().st_size > 0
                and not any(p.is_symlink() for p in (folder, src, obj)), "module contents " + name)
        require(cmds[name]["cmd"] == ["lean", "-j1", "-DmaxHeartbeats=4000000", "-DmaxRecDepth=32768",
                                      "-R", str(folder), "-o", str(obj), str(src)], "command " + name)
        roots = lib.search(path, lib.ORDER[name], stage, installed, body_proof=name == "Body")
        require(row["paths"][name] == roots, "visibility " + name)
        require(not cmds[name]["stderr"] and (name == "Audit" or not cmds[name]["stdout"]), "compiler output")
    reports = cmds["Audit"]["stdout"]
    require(lib.check_axioms(expected["Audit"], reports, lib.scalar.NAMESPACE) == row["audited"] == 11
            and len(reports.splitlines()) == 11, "assumption reports")
    names = [lib.BOUNDS, *expected]
    replay = cmds["replay"]
    lines = (replay["stdout"] + replay["stderr"]).splitlines()
    require(replay["cmd"] == ["leanchecker", "-v", *names]
            and Counter(lines) == Counter("replaying " + n for n in names), "incomplete replay")
    require(row["controls"] == ["stale_source", "edited_id", "return", "cell", "range", "missingUpper",
                                "missingLower", "missingWithin", "missingNonneg"], "missing controls")
    require(row["status"] == "pass" and row["stage"] == "replay", "incomplete proof")
    return answer


def selection(point):
    if m := re.fullmatch(r"edge-([01])", point):
        return lib.campaign.Case("reference", *lib.campaign.BOUNDARIES["reference"][int(m[1])])
    require(re.fullmatch(r"[0-9]+:[0-9]+", point), "invalid coordinate")
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    case, = lib.campaign.stream("draw", "reference", env=dict(env, EPHYRA_TESTS="0", EPHYRA_REPLAY=point))
    return case


def review(work):
    work = work.resolve()
    plan = read(work / "plan.json")
    stage = work / "support"
    bounds = Path(lib.BOUNDS.replace(".", "/"))
    files = [lib.ROOT / p for p in ("fuzz/linear_reference.py", "fuzz/Cargo.lock", "fuzz/proof_scalar.py",
                                   "fuzz/proof_campaign.py", "fuzz/scalar_comparison.py")]
    files += [lib.ROOT / bounds.with_suffix(".lean"), work / "proofs", stage / bounds.with_suffix(".olean"),
              work / "theseus"]
    require({str(p): lib.file_hash(p) for p in files} == plan["files"], "changed inputs")
    require(lib.file_hash(lib.campaign.BINARY) == plan["files"][str(work / "proofs")], "changed generator")
    require([p for p in stage.rglob("*") if not p.is_dir()] == [stage / bounds.with_suffix(".olean")],
            "shadow support")
    require(plan["installed"] == lib.campaign.checked("lake", "env", "printenv", "LEAN_PATH").strip(),
            "changed import roots")
    cases = plan["cases"]
    require(cases and not plan["credit"] and len(set(k for k, _ in cases)) == len(cases)
            and read(work / "completed.json") == dict(cases=len(cases), credit=False), "incomplete plan")
    output = {}
    for i, (point, case) in enumerate(cases):
        require(lib.asdict(selection(point)) == case, "changed Ephyra draw")
        path = work / str(i)
        row = read(path / "result.json")
        require(read(path / "input.json") == {k: row[k] for k in ["point", "case", "spec", "source",
                "body_class", "claim", "proposed"]} | {"status": "failed"}, "different prediction")
        output[point] = check_case(path, stage, plan["installed"], point, case, row)
    return output


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("pass one completed linear_reference.py directory")
    print(json.dumps(review(Path(sys.argv[1])), sort_keys=True))
