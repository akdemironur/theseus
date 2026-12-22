"""Opt-in trusted projection for the two scalar FOR examples.

Run at the repository root with python3 -I -B tests/framework/lowering/project.py OUT.
OUT must be new and outside the checkout. No imported Lean body is parsed.
This code trusts the pinned Clang dump and its source locations. JSON node
addresses resolve references within one invocation only. The durable identity
is a declaration owner and a zero-based path of raw child slots.
"""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
from collections import Counter
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent.relative_to(ROOT)
LOOPS = HERE / "loops.hpp"
KEY = HERE / "key.hpp"
PIN = "Ubuntu clang version 22.1.2 (1ubuntu1)"
CLANG = Path("/usr/bin/clang++-22")
IMPORTER = Path(".lake/build/bin/theseus")
INPUTS = {
    LOOPS: "f9e72fea83fe3f0ba8117ed6a94ce74bdc51a0ff53d885510a6ffa6b99f3593e",
    KEY: "6ecdbffb132c155c8d5b1bd13a5cc527c8e8862dc393ff742e61b92123255f87",
}

# Clang's dump contains transient addresses. Pin the projection and the two
# Lean inputs across regenerations. The manifest pins the raw bytes per run.
NORMALIZED = {
    "LowerTyped.lean": "f19ea38e9f30fa7e7499e1ef8d64f240ca938cfc5452c4a44f5686ca9b739b73",
    "LowerSource.lean": "61a33478acde080c0c0fe7d3c9384fd43119fc9fa55b812c59d7e1dfd075786e",
    "nodes.json": "8047adfa8f492c64a963f924a2f67e21dfc16a17baeef3c74a378dfbf63acba4",
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def ctor(*args):
    return "⟨" + ", ".join(args) + "⟩"


def string(v):
    require(isinstance(v, str) and v.isascii() and v.isprintable(), "invalid token")
    return json.dumps(v)


def opt(value):
    return "none" if value is None else "(some " + value + ")"


def shape(node, kind, arity, ty=None, cat=None):
    require(node.get("kind") == kind, f"unsupported node {node.get('kind')}, expected {kind}")
    kids = node.get("inner", [])
    require(len(kids) == arity, "unsupported children " + kind)
    require(node.get("type", {}).get("qualType") == ty, "unsupported type " + kind)
    require(node.get("valueCategory") == cat, "wrong category " + kind)
    require(not node.get("isImplicit") and not node.get("isInvalid"), "invalid node " + kind)
    return kids


class Typed:
    def __init__(self, tree):
        self.nodes = []
        self.decls = {}
        self.field = None
        self.units = {path: path.read_bytes() for path in INPUTS}
        require(tree["kind"] == "TranslationUnitDecl", "missing translation unit")
        self.roots = [n for n in tree["inner"] if not n.get("isImplicit")]
        require(len(self.roots) == 3, "wrong declaration count")
        record, function, other = self.roots
        implicit, field = shape(record, "CXXRecordDecl", 2)
        require(record.get("tagUsed") == "struct" and record["name"] == "SearchKey"
                and record.get("completeDefinition") and not record.get("bases")
                and implicit["isImplicit"], "unsupported record layout")
        require(record["loc"]["file"] == str(KEY.resolve())
                and record["loc"]["includedFrom"]["file"] == str(LOOPS.resolve())
                and function["loc"]["file"] == str(LOOPS.resolve()), "wrong source origins")
        shape(field, "FieldDecl", 0, "int")
        require(field["name"] == "value" and not field.get("isBitfield"), "wrong member")
        for fun in (function, other):
            self.index(fun, fun["mangledName"], [], LOOPS)
        self.index(record, "SearchKey", [], KEY)
        self.field = field
        for row in self.nodes:
            ref = row.pop("rawRef", None)
            if ref is not None:
                require(ref in self.decls, "unresolved reference")
                row["resolved"] = self.decls[ref]

    def at(self, node, file=LOOPS):
        begin = node["range"]["begin"]
        offset = begin["offset"]
        require(0 <= offset < len(self.units[file]), "bad source offset")
        require(begin.get("file", str(file.resolve())) == str(file.resolve()), "wrong file")
        ahead = self.units[file][:offset]
        line, col = ahead.count(b"\n") + 1, offset - ahead.rfind(b"\n")
        require((line, col) == (begin.get("line", line), begin["col"]), "bad source point")
        return f"{file}:{line}:{col}"

    def index(self, n, owner, path, file):
        if n == {} or n.get("isImplicit"):
            return
        row = {k: n[k] for k in ("kind", "type", "name", "valueCategory", "value",
               "opcode", "castKind", "isPostfix", "isArrow") if k in n}
        row.update(owner=owner, path=path, site=self.at(n, file),
                   edges=[i for i, c in enumerate(n.get("inner", [])) if c and not c.get("isImplicit")])
        if n["kind"] in ("ParmVarDecl", "VarDecl", "FieldDecl"):
            require(n["id"] not in self.decls, "declaration alias")
            key = dict(id=f"d{len(self.decls)}", owner=owner, path=path,
                       name=n["name"], kind=n["kind"], type=n["type"]["qualType"])
            self.decls[n["id"]] = key
            row["binding"] = key
        if "referencedDecl" in n:
            row["rawRef"] = n["referencedDecl"]["id"]
        if "referencedMemberDecl" in n:
            row["rawRef"] = n["referencedMemberDecl"]
        self.nodes.append(row)
        for i, child in enumerate(n.get("inner", [])):
            self.index(child, owner, path + [i], file)

    def binder(self, raw):
        b = self.decls[raw]
        return ctor(string(b["id"]), string(b["owner"]), str(b["path"]))

    def ref(self, n, ty="int"):
        shape(n, "DeclRefExpr", 0, ty, "lvalue")
        d = n["referencedDecl"]
        b = self.decls[d["id"]]
        require((d["name"], d["kind"], d["type"]["qualType"]) ==
                (b["name"], b["kind"], b["type"]), "stale declaration")
        return ctor(string(self.at(n)), self.binder(d["id"]))

    def rv(self, n):
        at = string(self.at(n))
        if n["kind"] == "IntegerLiteral":
            shape(n, "IntegerLiteral", 0, "int", "prvalue")
            require(n["value"].isdigit() and 0 <= int(n["value"]) < 2**31, "invalid int")
            return f"(.literal {at} {int(n['value'])})"
        place, = shape(n, "ImplicitCastExpr", 1, "int", "prvalue")
        require(n["castKind"] == "LValueToRValue", "unsupported cast")
        if place["kind"] == "MemberExpr":
            base, = shape(place, "MemberExpr", 1, "int", "lvalue")
            raw = place["referencedMemberDecl"]
            require(not place["isArrow"] and raw == self.field["id"]
                    and place["name"] == self.field["name"], "wrong field")
            p = f"(.field {string(self.at(place))} {self.ref(base, 'SearchKey')} {self.binder(raw)})"
        else:
            p = "(.localInt " + self.ref(place) + ")"
        return f"(.load {at} {p})"

    def test(self, n):
        a, b = shape(n, "BinaryOperator", 2, "bool", "prvalue")
        op = {"==": ".eq", "<": ".lt", ">=": ".ge"}.get(n["opcode"])
        require(op is not None, "unsupported comparison")
        return ctor(string(self.at(n)), op, self.rv(a), self.rv(b))

    def init(self, n):
        d, = shape(n, "DeclStmt", 1)
        v, = shape(d, "VarDecl", 1, "int")
        require(d.get("init") == "c" and not d.get("storageClass")
                and not d.get("tls"), "unsupported declaration")
        return ctor(self.binder(d["id"]), self.rv(v))

    def ret(self, n):
        v, = shape(n, "ReturnStmt", 1)
        return self.rv(v)

    def cycle(self, n, ref):
        d, hole, cond, inc, body = shape(n, "ForStmt", 5)
        require(hole == {}, "condition declaration")
        x, = shape(inc, "UnaryOperator", 1, "int", "lvalue")
        require(not inc["isPostfix"] and inc["opcode"] == "++", "wrong increment")
        tick = ctor(string(self.at(inc)), self.ref(x))
        temp, bypass, *extra, stop = shape(body, "CompoundStmt", 3 if ref else 4)
        by, cont = shape(bypass, "IfStmt", 2)
        shape(cont, "ContinueStmt", 0)
        update = None
        if extra:
            op, = extra
            lhs, rhs = shape(op, "CompoundAssignOperator", 2, "int", "lvalue")
            require(op["opcode"] == "+=" and op["computeLHSType"]["qualType"] == "int"
                    and op["computeResultType"]["qualType"] == "int", "wrong assignment")
            update = ctor(string(self.at(op)), self.ref(lhs), self.rv(rhs))
        st, ret = shape(stop, "IfStmt", 2)
        return ctor(self.init(d), self.test(cond), tick, self.init(temp),
                    self.test(by), opt(update), self.test(st), self.ret(ret))

    def function(self, f, ref):
        ty = "SearchKey &" if ref else "int"
        arg, block = shape(f, "FunctionDecl", 2, f"int ({ty})")
        require(f.get("inline") and not f.get("storageClass"), "wrong linkage")
        shape(arg, "ParmVarDecl", 0, ty)
        *decl, loop, last = shape(block, "CompoundStmt", 2 if ref else 3)
        return ctor(string(f["mangledName"]), self.binder(arg["id"]), str(ref).lower(),
                    opt(self.init(decl[0]) if decl else None), self.cycle(loop, ref), self.ret(last))

    def lean(self):
        first, second = self.roots[1:]
        text = ["import Theseus.Framework.Lower", "open Theseus.Framework.Lower",
                "namespace Theseus.Tests.Lowering",
                "def sum : Fn := " + self.function(first, False),
                "def find : Fn := " + self.function(second, True),
                "def field : Binder := " + self.binder(self.field["id"]),
                "end Theseus.Tests.Lowering", ""]
        return "\n".join(text)


def generate(out):
    require(Path.cwd() == ROOT and not out.is_relative_to(ROOT), "wrong input or output directory")
    out.mkdir(parents=True, exist_ok=False)
    for path, digest in INPUTS.items():
        require(sha(path) == digest, "changed source " + str(path))
    log = []

    def run(name, args):
        cmd = list(map(str, args))
        t0 = time.monotonic_ns()
        result = subprocess.run(cmd, capture_output=True, env={**os.environ, "LEAN_NUM_THREADS": "1"})
        log.append(dict(argv=cmd, elapsed_ns=time.monotonic_ns() - t0, exit=result.returncode))
        save(out / "commands.json", log)
        (out / name).write_bytes(result.stdout)
        (out / (name + ".stderr")).write_bytes(result.stderr)
        result.check_returncode()
        return result.stdout

    version = run("version", [CLANG, "--version"]).decode().splitlines()[0]
    require(version == PIN, "wrong Clang")
    raw = run("dump.json", [CLANG, "-x", "c++", "--target=x86_64-pc-linux-gnu",
              "-std=c++20", "-pedantic-errors", "-ffp-contract=off", "-fno-color-diagnostics",
              "-I" + str(HERE.resolve()), "-fsyntax-only", "-Xclang", "-ast-dump=json",
              "--", LOOPS.resolve()])
    tree = json.loads(raw)
    typed = Typed(tree)
    (out / "LowerTyped.lean").write_text(typed.lean())
    save(out / "nodes.json", typed.nodes)
    for case, path, kind in (("unsupported-node", [1, 1, 4, 1, 1], "BreakStmt"),
                             ("missing-cast", [1, 1, 2, 0], "DeclRefExpr")):
        bad = copy.deepcopy(tree)
        node = [n for n in bad["inner"] if not n.get("isImplicit")][1]
        for index in path:
            node = node["inner"][index]
        if case == "missing-cast":
            child, = node["inner"]
            node.clear()
            node.update(child)
        else:
            node["kind"] = kind
        try:
            Typed(bad).lean()
        except ValueError as exc:
            require(str(exc).startswith("unsupported node " + kind), "unexpected rejection")
            save(out / (case + ".json"), dict(path=path, rejected=str(exc)))
        else:
            raise ValueError("accepted " + case)
    native = [IMPORTER, "import", LOOPS, out / "LowerSource.lean",
              "--name", "Theseus.Tests.Lowering.program", "--include", HERE,
              "--library", "--declarations"]
    run("import", native + ["--write"])
    run("fresh", native)
    for name, digest in NORMALIZED.items():
        require(sha(out / name) == digest, "changed normalized input " + name)
    for path, digest in INPUTS.items():
        require(sha(path) == digest, "source changed during generation")
    inputs = [*INPUTS, CLANG, IMPORTER, Path(__file__).resolve().relative_to(ROOT)]
    save(out / "manifest.json", dict(schema="theseus.lower/v1", version=version,
         inputs={str(p): sha(p) for p in inputs}, files={p.name: dict(bytes=p.stat().st_size,
         sha256=sha(p)) for p in sorted(out.iterdir())}))


def modules(orders=False):
    """The comparison and control roots follow their own source-side proofs."""
    local = ["Select", "Direct", "Check", "Witness", "Controls", "Audit"]
    if orders:
        local.extend(["ExitSites", "ExitSitesAudit", "EntryStart", "EntryProof",
                      "EntryChecked", "EntryDirect", "EntryCases", "EntryControls", "EntryAudit",
                      "Reflect", "EntryReflect", "EntryReflectChecked", "EntryReflectDirect",
                      "ReflectNegative", "Profile", "Profiles", "EntryComplete", "AllOrders",
                      "ReflectAudit", "BranchProfile", "JoinChecks", "FindSymbolic",
                      "SumSymbolic", "SymbolicComplete", "SymbolicControls", "SymbolicResults",
                      "SymbolicAudit"])
    return (["tests.framework.KernelDeps", "tests.framework.AuditModules"] +
            ["Theseus.Framework.Lower" + name for name in
             ("", "Scopes", "Target", "Proof", "Check", "Control")] +
            ["LowerTyped", "LowerSource"] + ["tests.framework.lowering." + name for name in local])


def check(out, orders=False):
    """Focused replay against the already built project. No Lake build."""
    work = out / "objects"
    work.mkdir()
    library = Path(".lake/build/lib/lean").resolve()
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   env=env, text=True, timeout=60).strip()
    require(str(library) in path.split(os.pathsep), "missing project path")
    lean = Path(subprocess.check_output(["lake", "env", "which", "lean"],
                                       env=env, text=True, timeout=60).strip())
    checker = lean.with_name("leanchecker")
    env["LEAN_PATH"] = str(work) + os.pathsep + path
    # Lean selects one directory per top-level namespace. Mirror dependencies
    # read-only and compile the entire lowering family in the output directory.
    for existing in (library / "Theseus").rglob("*.olean*"):
        if not existing.is_file() or existing.name.startswith("Lower"):
            continue
        dest = work / existing.relative_to(library)
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.symlink_to(existing)
    log = dict(schema="theseus.lower.check/v1", lean_path=env["LEAN_PATH"],
               inputs={str(p): sha(p) for p in [lean, checker, out / "manifest.json",
                       Path("lean-toolchain"), Path("lake-manifest.json")]}, stages=[])

    def run(stage, cmd):
        args = list(map(str, cmd))
        filename = out / (stage + ".log")
        t0 = time.monotonic_ns()
        with filename.open("xb") as stream:
            result = subprocess.run(args, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=240)
        log["stages"].append(dict(name=stage, argv=args, elapsed_ns=time.monotonic_ns() - t0,
                                  exit=result.returncode, log_sha256=sha(filename)))
        save(out / "check.json", log)
        require(result.returncode == 0, f"failed {stage}, see {filename}")
        return filename.read_text()

    compiled = []
    for module in modules(orders):
        base = out if module in ("LowerTyped", "LowerSource") else ROOT
        local = Path(*module.split("."))
        src = base / local.with_suffix(".lean")
        obj = work / local.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists() and not obj.is_symlink(), "occupied output path")
        log["inputs"][str(src)] = sha(src)
        run(module, [lean, "-j1", "-R", base, "-o", obj, src])
        log["stages"][-1].update(object_sha256=sha(obj), object_bytes=obj.stat().st_size)
        compiled.append(module)
    replay = run("replay", [checker, "-v", *compiled])
    require(Counter(replay.splitlines()) == Counter("replaying " + m for m in compiled),
            "replay coverage mismatch")
    for pin, expected in log["inputs"].items():
        require(sha(Path(pin)) == expected, "changed input " + pin)
    log["replayed"] = compiled
    save(out / "check.json", log)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true", help="also check and replay the focused Lean modules")
    parser.add_argument("--orders", action="store_true",
                        help="include direct calls, reverse simulation, termination and exact costs")
    args = parser.parse_args()
    output = args.output.resolve()
    generate(output)
    if args.check or args.orders:
        check(output, args.orders)
