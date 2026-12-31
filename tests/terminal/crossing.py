"""Infer first prefix crossings and check overflow only through the first hit."""
from collections import defaultdict
from itertools import accumulate, permutations, product
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression
from overflow import HI, LO


OPS = {"prefix-ge": operator.ge, "prefix-gt": operator.gt,
       "prefix-le": operator.le, "prefix-lt": operator.lt,
       "prefix-eq": operator.eq, "prefix-ne": operator.ne}


def predictions(xs, key):
    """Compare the first mathematical hit with the first unrepresentable prefix."""
    if len(xs) > HI or not LO <= key <= HI or not all(LO <= x <= HI for x in xs):
        return dict.fromkeys(OPS)
    sums = list(accumulate(xs))
    invalid = next((i for i, x in enumerate(sums) if not LO <= x <= HI), len(xs) + 1)
    answers = {}
    for name, op in OPS.items():
        hit = next((i for i, x in enumerate(sums) if op(x, key)), len(xs))
        if invalid <= hit:
            answers[name] = None
        else:
            answers[name] = hit if hit < len(xs) else -1
    return answers


def overflow(name, xs, key):
    total = 0
    for i, x in enumerate(xs):
        if not LO <= total + x <= HI:
            return dict(index=i, accumulator=total, operator="+", operand=x,
                        exactResult=str(total + x), prefix=xs[:i + 1])
        total += x
        if OPS[name](total, key):
            break
    return None


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    infer = "--infer-crossing"
    batch = [dict(xs=[-1, 1], key=0), dict(xs=[1, -1], key=0)]
    choices = {}

    def visit(options, rows):
        if rows:
            cases.write_text(json.dumps(rows))
        data = cli("spec", infer, *(examples if rows else []))
        assert data["considered"] == len(OPS) and set(data["candidates"]) == options
        if len(options) == 1:
            name, = options
            assert data["decision"] == "unique" and data["keyRole"] == "comparison"
            assert data["arguments"] == ["--contract", name, *examples]
            choices[name] = data
            return
        assert data["decision"] == "ambiguous" and "arguments" not in data
        q = data["question"]
        probe = batch[len(rows)]
        assert dict(xs=q["xs"], key=q["key"]) == probe
        if not rows:
            assert data["batchInputs"] == batch
            draft = ["start", "--target", "limit", "--function", "prefix_ge", infer]
            assert cli(*draft, expect="ambiguous_contract", code=1)["question"] == q
            assert not list(root.iterdir())
        groups = defaultdict(set)
        answers = predictions(**probe)
        for name in options:
            groups[answers[name]].add(name)
        assert q["maxRemaining"] == max(map(len, groups.values()))
        assert {a["expected"]: set(a["contracts"]) for a in q["answers"]} == groups
        for answer, group in groups.items():
            visit(group, [*rows, dict(probe, expected=answer)])

    visit(set(OPS), [])
    assert choices.keys() == OPS.keys()
    # Existing answers to the old singletons become ambiguous when the
    # new predicates agree with the original ones on ties and rises.
    for old, new in (("prefix-le", "prefix-eq"), ("prefix-gt", "prefix-ne")):
        rows = [dict(xs=[x], key=0, expected=predictions([x], 0)[old]) for x in (0, 1)]
        cases.write_text(json.dumps(rows))
        pending = cli("spec", infer, *examples)
        assert set(pending["candidates"]) == {old, new} and pending["question"]["maxRemaining"] == 1
    for extra in [[infer], ["--infer-keyed"], ["--infer-distance"], ["--contract", "prefix-ge"]]:
        cli("spec", infer, *extra, expect="invalid_input", code=1)
    # A hit skips arithmetic on the suffix but the full input still has an int ABI.
    cases.write_text(json.dumps([dict(xs=[0, HI + 1], key=0, expected=0)]))
    cli("spec", infer, *examples, expect="invalid_input", code=1)

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/crossing"
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "crossing.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # [HI, 1] reaches HI at index zero. A strict comparison tries the next
    # addition, which fails before it can compare the mathematical sum.
    inputs = [([0, 1, -1], 0), ([0], 0), ([1], 0), ([4, -3, 6, -4, 5], 7),
              ([], 0), ([-3, 1, 2], 1), ([HI, 1], HI), ([HI - 1, 2], HI),
              ([LO, -1, 1], 0), ([LO, -1], LO), ([LO + 1, -2], LO),
              ([HI, 1, -1], 0), ([3, -1, -5, 10], -3), ([1, HI - 1, 1], HI),
              ([8, -5, 4, -4], 3), ([3, 0, 0, -2, 2], 3), ([HI, 0, 1, -1], HI)]
    for name in OPS:
        choice = choices[name]
        rows = [dict(xs=xs, key=k, expected=predictions(xs, k)[name]) for xs, k in inputs]
        if name == "prefix-ge":
            assert json.loads((project / cases.name).read_text()) == rows[:9]
        triples = [dict(xs=xs, key=0, expected=predictions(xs, 0)[name])
                   for xs in product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        assert cli("spec", *choice["arguments"])["objective"] == choice["objective"]
        faults = {i: f for i, (xs, k) in enumerate(inputs) if (f := overflow(name, xs, k))}
        assert faults.keys() == {i for i, row in enumerate(rows) if row["expected"] is None}
        for i in [1, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16]:
            wrong = -1 if i in faults else None
            if i == 1:
                wrong = -1 if rows[i]["expected"] == 0 else 0
            cases.write_text(json.dumps([dict(rows[i], expected=wrong)]))
            error = cli("spec", *choice["arguments"], expect="inconsistent", code=1)
            entry, = error["predictions"]
            assert error["index"] == 0 and entry["name"] == name
            assert entry["result"] == rows[i]["expected"] and entry.get("overflow") == faults.get(i)
        cases.write_text(json.dumps(rows))
        requests = [[infer, *examples], ["--infer-keyed", *examples], choice["arguments"]]
        for flags in requests:
            result = cli("spec", *flags)
            assert result["candidates"] == [name] and result["keyRole"] == "comparison"
            assert result["domain"] == choice["domain"] and result["objective"] == choice["objective"]
            assert result["exclusions"] == [dict(sample=i, overflow=f) for i, f in faults.items()]

        fn = name.replace("-", "_")
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, infer, *examples, expect="generated")
        contract = start["contract"]
        pointer_first = name in ["prefix-ge", "prefix-lt"]
        roles = ["data", "length", "key"] if pointer_first else ["key", "data", "length"]
        assert contract["name"] == name and contract["roles"] == roles
        assert contract["keyRole"] == "comparison" and contract["examples"] == len(rows)
        for flags in requests:
            assert cli("generate", *target, *flags, expect="generated")["created"] == []
        folder = root / "verification" / fn
        spec = (folder / "Spec.lean").read_text()
        proof = (folder / "Proof.lean").read_text()
        assert "theorem Audit.first " in proof and "theorem Audit.appendCall " in proof
        for i, row in enumerate(rows):
            assert (f"theorem Audit.sample{i} : ¬ allowed" in spec) == (row["expected"] is None)
            assert (f"theorem Audit.call{i} " in proof) == (row["expected"] is not None)
        cli("check", *target, expect="checked")

    # A predicate that stops on more signs admits more inputs because
    # arithmetic after the first hit is never checked. Check both
    # witnesses whenever neither set of stopping signs contains the other.
    stops = {name: {x for x in [-1, 0, 1] if op(x, 0)} for name, op in OPS.items()}
    for before, after in permutations(OPS, 2):
        delta = cli("diff-query", "--before", f"verification/{before.replace('-', '_')}/Spec.lean",
                    "--after", f"verification/{after.replace('-', '_')}/Spec.lean",
                    expect="query_changed", code=1)
        domain = ("narrower" if stops[before] > stops[after] else
                  "wider" if stops[before] < stops[after] else "incomparable")
        assert delta["domain"] == domain and delta["returnComparison"] == "different", (before, after, delta)
        assert (delta["reverseDomainWitness"] is not None) == (domain == "incomparable")
        excluded = {"domainWitness": "before" if domain == "wider" else "after", "returnWitness": None}
        if domain == "incomparable":
            excluded["reverseDomainWitness"] = "before"
        for field, missing in excluded.items():
            w = delta[field]
            predicted = predictions(w["xs"], w["key"])
            assert predicted[before] == w["before"] != w["after"] == predicted[after]
            assert (w["before"] is None) == (missing == "before")
            assert (w["after"] is None) == (missing == "after")

    cli("start", "--target", "wrong", "--function", "prefix_ge",
        "--contract", "prefix-gt", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "prefix_ge"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "crossing.json", expect="packed")
    original = source.read_text()
    assert original.count("sum >= key") == 1
    edited = original.replace("sum >= key", "sum > key")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    assert result["origin"]["sample"] == 0 and result["origin"]["xs"] == [0, 1, -1]
    assert result["witness"] == dict(xs=[0], key=0, expected=0, observed=-1)
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "crossing.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    alias = "\nconstexpr auto lower_bound = prefix_ge;\n"
    check_regression(compiler, replayed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
