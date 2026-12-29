"""Check Clang 22 and the Theseus expression reader against independent LP64 rules."""
from copy import deepcopy
from itertools import product
import json
import os
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
TYPES = {
    "bool": "bool", "uchar": "unsigned char", "int": "int", "uint": "unsigned int",
    "long": "long", "ulong": "unsigned long", "ll": "long long", "ull": "unsigned long long",
}
SPELLING = {name: key for key, name in TYPES.items()}
PAIRS = list(product(TYPES, repeat=2))
ARITH = ["+", "-", "*", "/", "%", "&", "|", "^"]
COMPARE = ["==", "!=", "<", ">", "<=", ">="]
SHIFT = ["<<", ">>"]
LOGICAL = ["&&", "||"]
COMPOUND = [op + "=" for op in ARITH + SHIFT]
BINARY = ARITH + COMPARE + SHIFT + LOGICAL + ["?:", "="] + COMPOUND
UNARY = ["+", "-", "~", "!"]


def promote(t):
    return "int" if t in ("bool", "uchar") else t


def common(a, b):
    # [expr.arith.conv]/1.5. Among promoted types, unsigned wins equal
    # ranks. A higher-rank signed type needs strictly more bits.
    rank = {"int": 1, "uint": 1, "long": 2, "ulong": 2, "ll": 3, "ull": 3}
    width = {"int": 32, "uint": 32, "long": 64, "ulong": 64, "ll": 64, "ull": 64}
    a, b = sorted(map(promote, (a, b)), key=lambda t: (rank[t], t.startswith("u")), reverse=True)
    if a.startswith("u") or not b.startswith("u") or width[a] > width[b]:
        return a
    return "u" + a


def core(t):
    return {"ll": "long", "ull": "ulong"}.get(t, t)


def erased(tree):
    tag, t, category, *args = tree
    return [tag, core(t), category, *map(erased, args)]


def term(tag, t, *args):
    return [tag, t, "prvalue", *args]


def value(x, target):
    loaded = term("LValueToRValue", x[1], x)
    if x[1] == target:
        return loaded
    k = "IntegralToBoolean" if target == "bool" else "IntegralCast"
    return term(k, target, loaded)


def binary(op, x, y, cond):
    a, b = x[1], y[1]
    t = common(a, b)
    if op in LOGICAL:
        return term(op, "bool", value(x, "bool"), value(y, "bool"))
    if op == "?:":
        if a == b:
            return [op, a, "lvalue", value(cond, "bool"), x, y]
        return term(op, t, value(cond, "bool"), value(x, t), value(y, t))
    if op in SHIFT:
        return term(op, promote(a), value(x, promote(a)), value(y, promote(b)))
    if op == "=":
        return [op, a, "lvalue", x, value(y, a)]
    if op in COMPOUND:
        rhs = promote(b) if op[:-1] in SHIFT else t
        return [op, a, "lvalue", x, value(y, rhs)]
    return term(op, "bool" if op in COMPARE else t, value(x, t), value(y, t))


def shape(j):
    if j["kind"] == "DeclRefExpr":
        tag = j["referencedDecl"]["id"]
    elif j["kind"] == "ImplicitCastExpr":
        tag = j["castKind"]
    elif j["kind"] == "ConditionalOperator":
        tag = "?:"
    else:
        tag = j["opcode"]
    return [tag, SPELLING[j["type"]["qualType"]], j["valueCategory"], *map(shape, j.get("inner", []))]


def clang_dump(tmp):
    lines = []
    for i, (a, b) in enumerate(PAIRS):
        args = f"{TYPES[a]} a, {TYPES[b]} b, int c"
        statements = ["c ? a : b" if op == "?:" else f"a {op} b" for op in BINARY]
        lines.append(f"void pair{i}p({args}) {{ " + "; ".join(statements) + "; }")
        lines.append(f"{TYPES[b]} convert{i}p({TYPES[a]} a) {{ return a; }}")
    for i, a in enumerate(TYPES):
        body = "; ".join(op + "a" for op in UNARY)
        lines.append(f"void unary{i}p({TYPES[a]} a) {{ {body}; }}")
    path = tmp / "matrix.cpp"
    path.write_text("\n".join(lines) + "\n")
    clang = os.getenv("CLANGXX") or which("clang++-22") or "clang++"
    dump = subprocess.check_output([clang, "-std=c++20", "--target=x86_64-pc-linux-gnu", "-pedantic-errors",
                                    "-w", "-fsyntax-only", "-Xclang", "-ast-dump=json", path])
    return {f["name"]: f for f in json.loads(dump)["inner"] if f["kind"] == "FunctionDecl"}


def cases(dump):
    for i, (a, b) in enumerate(PAIRS):
        fn = dump[f"pair{i}p"]["inner"]
        x, y, c = [[d["id"], t, "lvalue"] for d, t in zip(fn, (a, b, "int"))]
        for op, ast in zip(BINARY, fn[-1]["inner"], strict=True):
            compute = None
            if op in COMPOUND:
                compute = promote(a) if op[:-1] in SHIFT else common(a, b)
                for key in ("computeLHSType", "computeResultType"):
                    if ast[key]["qualType"] != TYPES[compute]:
                        raise ValueError((a, op, b, key, ast[key], compute))
            yield f"{a} {op} {b}", ast, binary(op, x, y, c), compute
        param, body = dump[f"convert{i}p"]["inner"]
        yield f"{a} to {b}", body["inner"][0]["inner"][0], value([param["id"], a, "lvalue"], b), None
    for i, a in enumerate(TYPES):
        param, body = dump[f"unary{i}p"]["inner"]
        x = [param["id"], a, "lvalue"]
        for op, ast in zip(UNARY, body["inner"], strict=True):
            t = "bool" if op == "!" else promote(a)
            yield f"{op}{a}", ast, term(op, t, value(x, t)), None


def wrong(t):
    # Prefer an alternative spelling erased to the same machine type.
    bad = {"long": "ll", "ll": "long", "ulong": "ull", "ull": "ulong", "int": "uint"}
    return {"qualType": TYPES[bad.get(t, "int")]}


def mutants(ast, compute):
    if compute:
        for key in ("computeLHSType", "computeResultType"):
            yield key, {**ast, key: wrong(compute)}
        yield "lost compound operator", {**ast, "kind": "BinaryOperator"}
    if ast["kind"] == "ImplicitCastExpr":
        # A return may narrow, but never with the wrong conversion kind.
        k = "IntegralCast" if ast["castKind"] == "IntegralToBoolean" else "IntegralToBoolean"
        yield "wrong implicit conversion", {**ast, "castKind": k}
        yield "wrong cast category", {**ast, "valueCategory": "lvalue"}
        changed = deepcopy(ast)
        load = changed if changed["castKind"] == "LValueToRValue" else changed["inner"][0]
        src = SPELLING[load["type"]["qualType"]]
        load["inner"][0]["referencedDecl"]["type"] = wrong(src)
        yield "wrong variable type", changed
        if ast["castKind"] != "LValueToRValue":
            dst = SPELLING[ast["type"]["qualType"]]
            mid = next(t for t in ("int", "uint", "long") if t not in (src, dst))
            extra = {**ast, "type": {"qualType": TYPES[mid]}, "castKind": "IntegralCast"}
            yield "spurious intermediate type", {**ast, "inner": [extra]}
        return
    yield "wrong result", {**ast, "type": wrong(SPELLING[ast["type"]["qualType"]])}
    for i, child in enumerate(ast["inner"]):
        if child["kind"] == "ImplicitCastExpr":
            # Remove an actual promotion, conversion or lvalue load.
            bad = deepcopy(ast)
            bad["inner"][i] = child["inner"][0]
            yield f"missing conversion {i}", bad
        else:
            bad = deepcopy(ast)
            bad["inner"][i]["valueCategory"] = "prvalue"
            yield f"lost glvalue {i}", bad


def import_and_run(tmp):
    """Run the ordinary CLI too, including conversions crossed by other features."""
    additions = [f"{TYPES[common(a, b)]} add{i}p({TYPES[a]} a, {TYPES[b]} b) {{ return a + b; }}"
                 for i, (a, b) in enumerate(PAIRS)]
    probe = """
int main() {
    long long negative = -1;
    unsigned long n = 0;
    if (negative + n != 18446744073709551615ULL) return 1;
    unsigned char c = 258u;
    unsigned char d = true ? c : static_cast<unsigned char>(3);
    const int left = 40;
    int right = 1;
    const int& selected = c ? left : right;
    try { int code = selected + d; throw code; }
    catch (int result) { return result; }
}
"""
    source = tmp / "add.cpp"
    source.write_text("\n".join(additions) + probe)
    cli = os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")
    env = dict(os.environ, CLANGXX=os.getenv("CLANGXX") or which("clang++-22") or "clang++")
    subprocess.run([cli, "import", source, tmp / "Add.lean", "--name", "additions", "--write"],
                   cwd=ROOT, env=env, check=True)
    result = subprocess.check_output([cli, source], cwd=ROOT, env=env, text=True)
    if result.strip() != "ok 42":
        raise ValueError(result)


def main():
    with TemporaryDirectory(prefix="theseus-integral-") as directory:
        tmp = Path(directory)
        matrix = tmp / "matrix.jsonl"
        checked = rejected = controls = 0
        with matrix.open("w") as out:
            for label, ast, expected, compute in cases(clang_dump(tmp)):
                if shape(ast) != expected:
                    raise ValueError((label, shape(ast), expected))
                unsupported = compute and core(compute) != core(expected[1])
                probes = [{"label": k, "ast": x} for k, x in mutants(ast, compute)]
                row = {"name": label, "ast": ast, "expected": None if unsupported else erased(expected),
                       "mutants": probes}
                print(json.dumps(row, separators=(",", ":")), file=out)
                checked += 1
                rejected += bool(unsupported)
                controls += len(probes)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        "tests/integral_conversions.lean", matrix], cwd=ROOT, check=True)
        import_and_run(tmp)
        print(f"LP64: {checked} Clang expressions, {checked - rejected} Theseus trees, "
              f"{rejected} unsupported compound assignments, {controls} mutations rejected")


if __name__ == "__main__":
    main()
