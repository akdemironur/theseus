"""Four diagnostic outcomes on a UTF-8 boundary. Does not edit the checkout."""
import argparse
import difflib
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


here = Path(__file__).resolve().parent
repo = here.parents[1]
cli = repo / ".lake/build/bin/theseus"
driver = repo / "scripts/theseus-interface"
tools = hashlib.sha256((here / "Rules.lean").read_bytes()).hexdigest()


def show(*parts):
    print(*parts, flush=True)


def require(condition, why):
    if not condition:
        raise ValueError(why)


def run(root, *cmd):
    p = subprocess.run([*cmd, "--json"], cwd=root, text=True, capture_output=True, timeout=420)
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} failed\n{p.stdout[-2500:]}{p.stderr[-2500:]}")
    return json.loads(p.stdout)


def prepare(root, code):
    root.mkdir()
    src = root / "decoder.cpp"
    src.write_text(code)
    clang = shutil.which("clang++-22") or shutil.which("clang++")
    require(clang, "Clang 22 is required")
    (root / "compile_commands.json").write_text(json.dumps([dict(directory=str(root),
        file=str(src), arguments=[clang, "-std=c++20", "-c", str(src)])]))
    run(root, cli, "init")
    run(root, cli, "inspect", "--target", "gate", "--function", "accept(int, int)")
    run(root, cli, "generate")
    target = root / "verification/gate"
    for name in ("Spec.lean", "Rules.lean"):
        shutil.copyfile(here / name, target / name)
    data = run(root, cli, "lock")
    require(data["boundary"]["profile"] == "semantic", "expected a semantic lock")
    show(f"    {root.name}/decoder.cpp    lock {data['lock'][:16]}    model {data['boundary']['model'][:16]}")
    return data["lock"]


def study(root, lock, stage, *options):
    result = run(root, driver, "--target", "gate", "--expect-lock", lock,
                 "--expect-rules", tools, "--out", stage, *options)
    if result["status"] != "unknown":
        require(result["replay"][-1] == "Proof", "expected successful kernel replay")
    show(f"    {result['status']}    {root.name}/{stage}/report.json")
    return result


def triple(row):
    a, b = map(int, row["input"].strip("()").split(","))
    return f"{a:02X} {b:02X} 80"


def demo(out):
    damaged = out / "argument-order"
    corrected = out / "saved-lead"
    source = (here / "decoder.cpp").read_text()
    saved = source.replace("return in_range(first(lead++, lead++), second);",
                           "const int saved = lead++;\n    return in_range(first(saved, lead++), second);")
    require(source != saved, "the C++ reproducer has changed")
    show("accept(lead, second)    final byte 80    six triples    C++20")
    show("    return in_range(first(lead++, lead++), second);")
    show("\n1   Bound argument permutations to arity 1")
    original = prepare(damaged, source)
    u = study(damaged, original, "bounded", "--arity", "1")
    require(u["status"] == "unknown" and all("arity" in x["cuts"] for x in u["rows"]),
            "the restricted traversal should be incomplete")
    require(not (damaged / "bounded/Proof.lean").exists(), "unexpected proof on an incomplete run")
    show("    all six searches cut at a two-argument call    no certificate")

    show("\n2   Keep the source and lock. Restore all argument orders")
    bad = study(damaged, original, "violation")
    require(bad["status"] == "incorrect" and "incorrect" in bad["theorems"],
            "expected a checked counterexample")
    row = bad["rows"][bad["index"]]
    require(row["first"] == ["normal", "0"] and bad["actual"] == ["normal", "1"],
            "expected the selected order to hide the error")
    show(f"    {triple(row)}    expected {row['expected']}    first {row['first'][1]}    witness {bad['actual'][1]}")
    show(f"    {len(bad['path'])} transitions    App.violation    App.incorrect")
    for c in bad["choices"]:
        show(f"    step {c['step']:2}    branch {c['branch']}/{c['arity']} (zero based)    {c['site']}")
    require(any(c["branch"] == 1 and "first" in c["site"] for c in bad["choices"]), "missing alternate order")

    show("\n3   Sequence the lead capture. Keep the specification and rules")
    show("".join(difflib.unified_diff(source.splitlines(True), saved.splitlines(True),
                                    fromfile="before", tofile="after", n=1)).rstrip())
    fixed = prepare(corrected, saved)
    require(fixed != original, "source fix must have a new contract lock")
    weak = study(corrected, fixed, "hidden")
    require(weak["status"] == "insufficient_abstraction" and "missing" in weak["theorems"],
            "expected a correct implementation with a deficient rule interface")
    show(f"    App.result    {sum(r['leaves'] for r in weak['rows'])} terminal paths checked")
    show("    App.missing   one interval must serve all rows with the same visible lead")
    for i in weak["conflict"]:
        r = weak["rows"][i]
        show(f"    row {i}    {triple(r)}    required {r['expected']}    visible []")
    best = weak["minimum"]
    require(best["mask"] == [0, 1] and best["price"] == 2, "unexpected minimum")
    show(f"    App.optimal   cost {best['price']}    " +
         " + ".join(weak["names"][i] for i in best["mask"]) + "    16 possible masks")

    show("\n4   Replay with the synthesized mask under the same lock")
    ok = study(corrected, fixed, "repaired", "--mask", ",".join(map(str, best["mask"])))
    require(ok["status"] == "verified" and ok["table"] == best["table"], "repair failed")
    require(weak["rows"] == ok["rows"], "machine traversal changed when only the mask changed")
    answers = {(key[0], tuple(key[1])): b for key, b in ok["table"]}
    for view in sorted({v for _, v in answers}):
        interval = "80..BF" if answers[0, view] else "A0..BF" if answers[1, view] else "80..9F"
        show(f"    [E0, ED] = {list(view)}    second byte in {interval}")

    # The output directory was created by this run. Only its generated
    # placeholder is replaced, never a proof in the user's original project.
    show("\n5   Lift the interval decisions from six rows to all 16 × 64 pairs")
    evidence = (corrected / "repaired/Proof.lean").read_text()
    lift = (here / "Lift.lean.in").read_text()
    (corrected / "verification/gate/Proof.lean").write_text(evidence + lift)
    audit = run(corrected, cli, "trust", "--target", "gate", "--expect-lock", fixed)
    require(audit["trust"]["replay"] == "empty-kernel", "missing independent audit")
    (corrected / "trust.json").write_text(json.dumps(audit, indent=2) + "\n")
    show("    App.frontier          exact criterion for all 16 masks")
    show("    App.intervalPolicy    1024 input pairs at the rule level")
    show("    App.result            six triples at the machine level")
    show("    theseus trust         semantic    empty-kernel")
    show(f"\nProofs, full branch indices and reports in {out}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new directory for both source versions and all evidence")
    args = parser.parse_args()
    directory = args.out
    if directory:
        directory.mkdir(parents=True, exist_ok=False)
    else:
        directory = Path(tempfile.mkdtemp(prefix="theseus-utf8-"))
    show("Artifacts", directory.resolve())
    demo(directory.resolve())
