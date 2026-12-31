"""Compare generated specifications without a toolchain, build or project."""
from bisect import bisect_left, bisect_right
from itertools import product
import json
import operator
import os
from pathlib import Path
import subprocess
import sys
import tempfile


READINGS = Path(__file__).resolve().parents[2] / "examples/terminal/readings"


def check_named_queries(exe, specs):
    """Cross-check every ordered pair of real generator outputs from query.py."""
    counts = dict(equal=operator.eq, ne=operator.ne, lt=operator.lt, le=operator.le,
                  gt=operator.gt, ge=operator.ge)
    searches = {"lower-bound": bisect_left, "upper-bound": bisect_right}
    assert set(specs) == {f"count-{op}" for op in counts} | searches.keys()
    paths = dict(specs)

    def predict(name, xs, key):
        if name in searches:
            return searches[name](xs, key) if xs == sorted(xs) else None
        if name == "readings":
            return sum(0 <= x <= key for x in xs)
        op = counts[name.split("-", 1)[1]]
        return sum(op(x, key) for x in xs)

    def compare(a, b, same_return):
        proc = subprocess.run([exe, "diff-query", "--before", paths[a], "--after", paths[b], "--json"],
                              capture_output=True, text=True, timeout=20, env=dict(os.environ, PATH=""))
        row = json.loads(proc.stdout)
        assert (proc.returncode, row["status"]) == (
            (0, "query_unchanged") if a == b else (1, "query_changed")), (a, b, row)
        domain = "same" if (a in searches) == (b in searches) else "wider" if a in searches else "narrower"
        assert row["domain"] == domain and (row["domainWitness"] is None) == (domain == "same")
        assert (row["returnWitness"] is None) == same_return, (a, b, row)
        assert row["returnComparison"] == ("same_on_shared_int32" if same_return else "different")
        for kind in ("domainWitness", "returnWitness"):
            w = row[kind]
            if w is not None:
                assert (None in (w["before"], w["after"])) == (kind == "domainWitness"), (a, b, w)
                assert predict(a, w["xs"], w["key"]) == w["before"] != w["after"] == predict(
                    b, w["xs"], w["key"]), (a, b, w)

    aliases = [{"count-lt", "lower-bound"}, {"count-le", "upper-bound"}]
    for a, b in product(specs, repeat=2):
        compare(a, b, a == b or {a, b} in aliases)

    # Use the SDK's expression for each explicit filter in a generated count layout.
    with tempfile.TemporaryDirectory() as tmp:
        template = specs["count-equal"].read_text()
        for suffix, op in dict(equal="==", ne="!=", lt="<", le="<=", gt=">", ge=">=").items():
            clauses = json.dumps([[op, "key"]], separators=(",", ":"))
            spec = subprocess.check_output([exe, "spec", "--count-where", clauses, "--json"],
                                           cwd=tmp, text=True, timeout=20, env=dict(os.environ, PATH=""))
            path = Path(tmp) / f"where-{suffix}.lean"
            path.write_text(f"-- Theseus count-where {clauses}\n" +
                            template.replace("xs.count key", json.loads(spec)["objective"]))
            paths[path.stem] = path
        for name in specs:
            suffix = {"lower-bound": "lt", "upper-bound": "le"}.get(name, name.removeprefix("count-"))
            compare(name, f"where-{suffix}", True)
            compare(f"where-{suffix}", name, True)
        paths["readings"] = READINGS / "Reviewed.lean"
        compare("readings", "upper-bound", False)
        compare("upper-bound", "readings", False)


def exercise(root, exe):
    before, after = root / "before.lean", root / "after.lean"
    flags = ["--before", before.name, "--after", after.name]

    def cli(*args, expect, code=1):
        original = {p: p.read_bytes() for p in root.iterdir()}
        proc = subprocess.run([exe, "diff-query", *args, "--json"], cwd=root, env=dict(os.environ, PATH=""),
                              text=True, capture_output=True, timeout=20)
        assert proc.stdout, proc.stderr
        result = json.loads(proc.stdout)
        assert (proc.returncode, result["status"]) == (code, expect), str(result)[:2000]
        assert not ({"trust", "lock"} & result.keys())
        assert {p: p.read_bytes() for p in root.iterdir()} == original
        return result

    def compare(left, right, changes, domain="same"):
        before.write_text(left)
        after.write_text(right)
        data = cli(*flags, expect="query_changed" if changes else "query_unchanged", code=int(bool(changes)))
        assert data["scope"] == "spec-only" and data["domain"] == domain
        assert sorted(data["changes"]) == sorted(changes), data
        if domain == "same":
            assert data["domainWitness"] is None
        if "objective" not in changes:
            assert data["returnWitness"] is None
        return data

    reviewed = (READINGS / "Reviewed.lean").read_text()
    bare = "".join(s for s in reviewed.splitlines(keepends=True) if not s.startswith("theorem Audit.sample"))
    compare(reviewed, reviewed, [])
    same = cli("--before", before, "--after", before, expect="query_unchanged", code=0)
    assert same["before"] == same["after"] and same["changes"] == []
    examples = compare(bare, reviewed, ["examples"])
    assert examples["before"]["examples"] == []
    assert examples["after"]["examples"] == json.loads((READINGS / "cases.json").read_text())

    slots = bare.replace("privateSlots : Nat := 5", "privateSlots : Nat := 6")
    assert compare(bare, slots, ["slots"])["slotDelta"] == 1
    assert compare(slots, bare, ["slots"])["slotDelta"] == -1
    reorder = slots.replace(".num xs.length, .num key", ".num key, .num xs.length")
    layout = compare(bare, reorder, ["roles", "slots"])
    assert layout["before"]["roles"] == ["data", "length", "key"]
    assert layout["after"]["roles"] == ["data", "key", "length"]

    def threshold(op, symbol, value=42):
        return bare.replace('[">=",0]', f'["{op}",{value}]').replace(
            "≥ (0 : Int)", f"{symbol} ({value} : Int)")

    edge = compare(threshold(">=", "≥"), threshold(">", ">"), ["objective"])
    w = edge["returnWitness"]
    assert w["xs"] == [42] and w["key"] >= 42 and (w["before"], w["after"]) == (1, 0)
    adjacent = compare(threshold(">", ">", 41), threshold(">=", "≥"), ["objective"])
    assert adjacent["returnWitness"] is None

    # The only key below MIN+1 is MIN, and the only key above MAX-1 is MAX.
    # An out-of-range probe would make the other filter appear satisfiable.
    def exact(value, op):
        return threshold("==", "=", value).replace('["<=","key"]', f'["{op}","key"]').replace(
            "x ≤ key", f"x {op} key")

    for bound, step, op, test in [(-2**31, 1, ">", operator.gt), (2**31 - 1, -1, "<", operator.lt)]:
        for left, right in [(bound + step, bound), (bound, bound + step)]:
            result = compare(exact(left, op), exact(right, op), ["objective"])
            w = result["returnWitness"]
            x, = w["xs"]
            assert x == bound + step and w["key"] == bound
            expected = [int(x == limit and test(x, w["key"])) for limit in (left, right)]
            assert [w["before"], w["after"]] == expected

    strict = bare.replace('["<=","key"]', '["<","key"]').replace("x ≤ key", "x < key")
    dropped = compare(reviewed, strict, ["examples", "objective"])
    assert dropped["exampleConflicts"] == [
        dict(index=i, xs=[x], key=x, before=1, after=0) for i, x in [(1, 0), (3, 1)]]

    expr = "xs.countP (fun x => decide (x ≥ (0 : Int) ∧ x ≤ key))"
    named = bare.split("\n", 1)[1]
    equal = named.replace(expr, "xs.count key")
    alias = '-- Theseus count-where [["==","key"]]\n' + named.replace(
        expr, "xs.countP (fun x => decide (x = key))")
    equivalent = compare(alias, equal, ["objective"])
    assert equivalent["before"]["name"] == "count-where"
    assert equivalent["after"]["name"] == "count-equal" and equivalent["returnWitness"] is None

    less = named.replace(expr, "xs.countP (fun x => decide (x < key))")
    lower = named.replace(expr, "xs.findIdx (fun x => decide (key ≤ x))").replace(
        "xs.length ≤ 2147483647", "xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)")
    def filtered(name, clauses):
        scan = subprocess.check_output([exe, "spec", "--" + name, clauses, "--json"],
                                       cwd=root, text=True, timeout=20, env=dict(os.environ, PATH=""))
        ty = "Int" if name in ("index-where", "last-index-where") else "Nat"
        binder = "key" if any(rhs == "key" for _, rhs in json.loads(clauses)) else "_"
        return f"-- Theseus {name} {clauses}\n" + named.replace(
            "(key : Int) : Nat := " + expr,
            f"({binder} : Int) : {ty} := " + json.loads(scan)["objective"])

    for mode in ("count-where", "find-where", "since-last-where", "last-end-where", "longest-run-where",
                 "any-where", "all-where", "index-where", "last-index-where", "prefix-where", "suffix-where"):
        a = filtered(mode, '[["==","key"]]')
        b = filtered(mode, '[[">=","key"],["<=","key"]]')
        c = filtered(mode, '[[">=","key"]]')
        assert compare(a, b, ["objective"])["returnComparison"] == "same_on_shared_int32"
        assert compare(a, c, ["objective"])["returnComparison"] == "different"

    # Any singleton yields the same result for these four operations.
    runs = {name: filtered(name, '[["==","key"]]') for name in
            ("prefix-where", "suffix-where", "longest-run-where", "count-where")}
    for a, b in product(runs, repeat=2):
        if a != b:
            change = compare(runs[a], runs[b], ["objective"])
            assert change["returnComparison"] == "different"
            assert len(change["returnWitness"]["xs"]) in (2, 3)

    # The first failing index is also the length of the valid prefix.
    # On a reversed list it gives the length of the valid suffix.
    for a, b in [("prefix-where", "find-where"), ("suffix-where", "since-last-where")]:
        valid = filtered(a, '[[">=","key"]]')
        invalid = filtered(b, '[["<","key"]]')
        for old, new in [(valid, invalid), (invalid, valid)]:
            same = compare(old, new, ["objective"])
            assert same["returnComparison"] == "same_on_shared_int32" and same["returnWitness"] is None
        off_by_one = filtered(b, '[["<=","key"]]')
        witness = compare(valid, off_by_one, ["objective"])["returnWitness"]
        assert witness["xs"] == [witness["key"]] and (witness["before"], witness["after"]) == (1, 0)

    # A tautological predicate hides the different miss convention on all nonempty inputs.
    total = '[[">=",-2147483648]]'
    length = filtered("find-where", total)
    sentinel = filtered("index-where", total)
    miss = compare(length, sentinel, ["objective"])["returnWitness"]
    assert miss["xs"] == [] and (miss["before"], miss["after"]) == (0, -1)

    # Equal predicates separate on a repeated hit. If both predicates
    # are impossible they agree everywhere on signed 32-bit inputs.
    for left, right in [("index-where", "last-index-where"), ("last-index-where", "index-where")]:
        for clauses in ('[["==","key"]]', total, '[["==",2147483647]]'):
            change = compare(filtered(left, clauses), filtered(right, clauses), ["objective"])
            w = change["returnWitness"]
            assert change["returnComparison"] == "different" and len(w["xs"]) == 2
            assert w["xs"][0] == w["xs"][1]
            assert (w["before"], w["after"]) == ((0, 1) if left == "index-where" else (1, 0))
        a = filtered(left, '[["<",-2147483648]]')
        b = filtered(right, '[[">",2147483647]]')
        same = compare(a, b, ["objective"])
        assert same["returnComparison"] == "same_on_shared_int32" and same["returnWitness"] is None

    # Neither difference has a singleton witness.
    any_hit = filtered("any-where", '[["==","key"]]')
    all_hit = filtered("all-where", '[["==","key"]]')
    empty = compare(any_hit, all_hit, ["objective"])["returnWitness"]
    assert empty["xs"] == [] and (empty["before"], empty["after"]) == (0, 1)
    duplicate = compare(any_hit, equal, ["objective"])["returnWitness"]
    assert duplicate["xs"] == [duplicate["key"]] * 2
    assert (duplicate["before"], duplicate["after"]) == (1, 2)

    # These agree on all sorted calls. Coverage for a single operation
    # cannot establish that result for two different scan families.
    last_end = filtered("last-end-where", '[["<","key"]]')
    limited = compare(lower, last_end, ["domain", "objective"], "wider")
    assert limited["returnWitness"] is None and limited["returnComparison"] == "unresolved"
    for left, right, domain in [(less, lower, "narrower"), (lower, less, "wider")]:
        data = compare(left, right, ["domain", "objective"], domain)
        assert data["returnWitness"] is None
        w = data["domainWitness"]
        assert sorted(w["xs"]) != w["xs"]
        n = sum(x < w["key"] for x in w["xs"])
        assert (w["before"], w["after"]) == ((n, None) if domain == "narrower" else (None, n))

    both = compare(equal, lower, ["domain", "objective"], "narrower")
    w = both["returnWitness"]
    assert both["domainWitness"] and sorted(w["xs"]) == w["xs"]
    assert w["xs"].count(w["key"]) == w["before"] != w["after"]
    assert w["after"] == sum(x < w["key"] for x in w["xs"])

    after.write_text(reviewed + '\n#eval IO.FS.writeFile "should-not-run" "changed"\n')
    cli(*flags, expect="unsupported")
    after.write_text(reviewed.replace("objective [-1] (1) = 0", "objective [-1] (1) = 1"))
    cli(*flags, expect="inconsistent")
    for invalid in [flags[:2], flags[2:], flags + flags[:2], flags + ["--target", "counts"]]:
        cli(*invalid, expect="invalid_input")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
