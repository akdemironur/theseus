"""Read the specific public model and two native translations as data only."""
from collections import Counter
from hashlib import sha256
import json
import re

BASE = "tests/framework/finite/"
HEADER = BASE + "stack.hpp"
CLIENT = BASE + "client.cpp"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(pattern, text):
    values = re.findall(pattern, text, re.M)
    require(len(values) == 1, "expected one occurrence of " + pattern)
    return values[0]


def key(name):
    return "_Z" + str(len(name.encode())) + name + "Ri"


def declarations(text, names):
    functions = {}
    for mod, symbol, stamps in (("StackHeader", "header", [HEADER]),
                                ("StackProgram", "program", [CLIENT, HEADER])):
        raw = text["@" + mod + ".lean"]
        require(re.findall(r"^def BitStack\.(\w+) :", raw, re.M) == [symbol, symbol + "_declarations"],
                "translation declarations")
        payload = raw.rsplit("⟨", 1)[1].removesuffix("⟩\n")
        stamp = lambda s: sha256(s.encode()).hexdigest()
        require(re.findall(r"^-- (\S+) SHA256 (\w+)$", raw, re.M) ==
                [("Declarations", stamp(payload))] + [(f, stamp(text[f])) for f in stamps], "stale translation")
        require(re.findall(r'\("([^"]+)", \[\("FunctionDecl", "(\w+)", "(\w+)", "([^"]+)"\)\]\)', payload)
                == [(HEADER, n, key(n), "int (int &)") for n in names], "declaration keys or signatures")
        bodies = raw.split("{ funcs := [")[1].split("],\n  records :=")[0].split(",\n            { name := ")
        functions[mod] = [bodies[0].removeprefix("{ name := "), *bodies[1:]]
        require([body.split('"')[1] for body in functions[mod]] ==
                [key(n) for n in names] + (["main"] if symbol == "program" else []), "function inventory")
    require(functions["StackProgram"][:-1] == functions["StackHeader"], "header body prefix")
    return functions["StackProgram"][-1]


def table(model):
    # Derive the finite index from the supplied states, action order and
    # names. Row values are an independent reading of this pinned model.
    states = json.loads(unique(r"^  states := (.*)$", model))
    actions = unique(r"^  actions := \[(.*)\]$", model).split(",")
    labels = re.findall(r'^    \| (\.\w+(?: \w+)?) => "(\w+)"$', model, re.M)
    require(actions == [".push false", ".push true", ".pop", ".size"] == [a for a, _ in labels],
            "action coverage")
    create = unique(r'^  create := "(\w+)"$', model)
    release = unique(r'^  release := "(\w+)"$', model)
    keys = [create, *[name for _, name in labels], release]
    require(len(set(keys)) == 6 and len(states) == 7 and
            all(type(xs) is list and len(xs) <= 2 and all(type(b) is bool for b in xs)
                for xs in states), "state or key inventory")

    def code(xs):
        return (1 << len(xs)) + sum(bit << i for i, bit in enumerate(xs))

    require(sorted(map(code, states)) == list(range(1, 8)), "encoding collision")
    rows = []

    def add(name, old, new, reply, effect):
        rows.append(dict(id=len(rows), operation=name, key=key(name), before=old, after=new,
                         reply=reply, effect=effect, proofSite="BitStack.operations"))

    add(create, 0, code([]), 1, "create")
    for xs in states:
        add(release, code(xs), 0, 0, "release")
    for op, name in labels:
        for xs in states:
            if op.startswith(".push"):
                ok = len(xs) < 2
                out, reply, tag = ([op.endswith("true")] + xs if ok else xs), int(ok), "push" if ok else "full"
            elif op == ".pop":
                out, reply, tag = xs[1:], int(xs[0]) if xs else 2, "pop" if xs else "empty"
            else:
                out, reply, tag = xs, len(xs), "size"
            require(out in states, "domain closure")
            add(name, code(xs), code(out), reply, tag)
    return keys, rows


def review(text):
    model = text[BASE + "StackModel.lean"]
    keys, rows = table(model)
    source = text[HEADER]
    definitions = [(i, m[1]) for i, line in enumerate(source.splitlines(), 1)
                   if (m := re.fullmatch(r"int (\w+)\(int& word\) \{", line))]
    require([name for _, name in definitions] == keys, "header names")
    main = declarations(text, keys)
    calls = re.findall(r"^    int (\w+) = (\w+)\(storage\);$", text[CLIENT], re.M)
    targets = re.findall(r'Theseus.Expr.call\s+\{[^}]*\}\s+"(\w+)"\s+\[Theseus.Expr.var\s+\{[^}]*\}\s+"(\w+)"\]', main)
    storage = re.search(r'Theseus.Stmt.decl\s+\{ id := "(\w+)"', main)[1]
    require(len(calls) == len(targets) == main.count("Theseus.Expr.call") == 9 and
            targets == [(key(op), storage) for _, op in calls], "receiver or call order")
    cells = {(row["operation"], row["before"]): row for row in rows}
    require(len(cells) == 36 and Counter(r["effect"] for r in rows) ==
            dict(create=1, push=6, full=8, pop=6, empty=1, size=7, release=7), "row coverage")
    cursor, result, used = 0, 0, []
    for power, (local, name) in enumerate(calls):
        require((name, cursor) in cells, "inadmissible call")
        row = cells[name, cursor]
        cursor = row["after"]
        result += row["reply"] * 10**power
        used.append(dict(local=local, row=row["id"], reply=row["reply"]))
    require(cursor == 0 and result == int(unique(r"^def answer : Int := (\d+)$", model)), "client answer")
    return dict(rows=rows, calls=used, outputs=result, methods=[
        dict(name=name, key=key(name), headerLine=line, rows=[r["id"] for r in rows if r["operation"] == name])
        for line, name in definitions])
