"""Static, source-only comparison of the public stack entry split."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = "tests/framework/finite-open/"
ENTRY = "@OpenEntry.lean"
SITES = "verification/deterministic/finite-cost/open-sites.json"
PIN = "d69e30e6e424c21bad8083defc2e93fdb47d5fe1d7c06e4b207c5f36bfcc8204"
POSITIVE = ["OpenModel", "OpenProvider", "OpenClient", "OpenLink", "OpenWitness", "OpenOutcome"]
ADAPTERS = ["ParametricClient", "EntryLink", "ProjectEntry"]
CONTROLS = ["OpenClientControls", "OpenControls", "OpenAudit"]
PRIOR = POSITIVE + ADAPTERS + CONTROLS
SELECTED = PRIOR + ["EntryAudit"]
PREVIOUS = ["StackModel", "StackProvider", "StackClient", "StackLink", "StackWitness", "StackOutcome"]
INVOCATIONS = {
    "OpenProvider": ("provider", "cpp_verify finite using link"),
    "OpenClient": ("caller", "cpp_client finite using publicAPI"),
    "OpenLink": ("link", "cpp_finite_link operations with caller entry entryBody"),
    "OpenWitness": ("witness", "cpp_finite_witness 1024"),
    "OpenOutcome": ("outcome", "cpp_finite_outcome linked with witness"),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def path(name):
    if name in SELECTED:
        base = BASE
    elif name == "StackOutcome":
        base = "tests/framework/finite-automatic/"
    elif name.startswith("Stack"):
        base = "tests/framework/finite/"
    else:
        base = "Theseus/Framework/"
    return base + name + ".lean"


def load(directory, projected):
    raw = (HERE / "open.sha256").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "changed open inventory")
    data, pins = {}, {}
    for line in raw.decode().splitlines():
        digest, rel = line.split("  ")
        f = projected.absolute() if rel == ENTRY else ROOT / rel
        require(f.is_file() and f.resolve(strict=True) == f and rel not in data, "path " + rel)
        payload = f.read_bytes()
        require(sha256(payload).hexdigest() == digest, "source pin " + rel)
        data[rel], pins[rel] = payload.decode(), digest
    old = runpy.run_path(str(HERE / "check.py"))
    original, oldpins = old["load"](directory)
    require({p.name for p in (ROOT / BASE).iterdir() if p.name != "README.md"} ==
            {m + ".lean" for m in SELECTED}, "unreviewed open fixture")
    return old, original | data, oldpins | pins


def projection(text):
    stack = runpy.run_path(str(HERE / "stack.py"))
    table = stack["review"](text)
    main = stack["declarations"](text, [m["name"] for m in table["methods"]])
    body = re.fullmatch(r'"main",\s+params := \[\],\s+result := Theseus.Ty.int,\s+'
                        r'body := (Theseus.Stmt.block.*),\s+nonThrowing := false }', main, re.S)
    header = 'import Theseus.Declarations\n\ndef BitStack.entryBody : Theseus.Stmt :=\n'
    # Preserve quoted strings verbatim, including source locations and escapes.
    tokens = lambda s: re.findall(r'"(?:\\.|[^"\\])*"|\w+|[^\w\s]', s)
    require(body and text[ENTRY].startswith(header) and
            tokens(body[1]) == tokens(text[ENTRY][len(header):]), "projected entry")
    return dict(calls=table["calls"], answer=table["outputs"], rows=len(table["rows"]),
                bodyAtoms=len(tokens(body[1])), sha256=sha256(text[ENTRY].encode()).hexdigest())


def closure(clean):
    # Exclude old proofs even from the graph. Native header and program remain.
    modules = {}
    for f in clean:
        if not f.endswith(".lean") or f.startswith(("tests/framework/finite/", "tests/framework/finite-automatic/")):
            continue
        name = Path(f.lstrip("@")).stem if f.startswith(("@", BASE)) else f[:-5].replace("/", ".")
        require(name not in modules, "module collision")
        modules[name] = f

    def reach(start):
        todo, found = [start], set()
        while todo:
            name = todo.pop()
            if name in found or name.split(".")[0] in ("Iris", "Std", "Lean"):
                continue
            require(name in modules, "unknown module " + name)
            found.add(name)
            source = clean[modules[name]]
            imports = re.findall(r"^import ([\w.]+)[ \t]*$", source, re.M)
            require(len(set(imports)) == len(re.findall(r"^\s*(?:(?:private|public) )?import\b", source, re.M)),
                    "import shape " + name)
            todo.extend(imports)
        return {modules[n] for n in found}

    roots = {m: reach(m) for m in SELECTED + ["Main", "OpenEntry"]}
    roles = {
        "OpenEntry": ("", ""),
        "OpenModel": ("", "Finite FiniteAPI"),
        "ParametricClient": ("", "Finite FiniteAPI FiniteClient"),
        "EntryLink": ("", "Finite FiniteAPI FiniteSequence FiniteLink"),
        "OpenProvider": ("OpenModel StackHeader", "Finite FiniteAPI FiniteMode FiniteSequence"),
        "OpenClient": ("OpenModel OpenEntry ParametricClient", "Finite FiniteAPI FiniteClient"),
        "OpenWitness": ("StackProgram", "FiniteWitness"),
        "ProjectEntry": ("StackProgram", ""),
    }
    for name, (local, engines) in roles.items():
        allowed = {modules[name]} | {modules[s] for s in local.split()} | {path(s) for s in engines.split()}
        visible = {f for f in roots[name] if f.startswith(("tests/", "@", "Theseus/Framework/Finite"))}
        require(visible == allowed, "role scope " + name)
        require(("Theseus/Library/Execution.lean" in roots[name]) == (name == "OpenWitness"),
                "execution scope " + name)
    require(roots["OpenLink"] == roots["OpenClient"] | roots["OpenProvider"] | roots["EntryLink"] |
            {"@StackProgram.lean", path("OpenLink")}, "link scope")
    expected = roots["OpenLink"] | roots["OpenWitness"] | {path("OpenOutcome"), path("FiniteOutcome")}
    require(roots["OpenOutcome"] == expected, "outcome scope")
    require(not any(f.startswith("Theseus/Applications/") for f in expected), "imported application")
    controls = {path(n) for n in CONTROLS}
    require(controls <= roots["OpenAudit"] and not expected & controls and path("ProjectEntry") not in expected,
            "positive/control separation")
    before = roots["OpenAudit"] | roots["ProjectEntry"]
    require(re.findall(r"^import (\S+)$", clean[path("EntryAudit")], re.M) ==
            ["StackProgram", "ProjectEntry", "OpenAudit"] and
            roots["EntryAudit"] == before | {path("EntryAudit")} and
            path("ProjectEntry") not in roots["OpenAudit"] and path("EntryAudit") not in before,
            "downstream audit scope")
    return roots


def inputs(text, answer):
    src = lambda m: text[path(m)]
    claim = f"def answer : Int := {answer}\n\n"
    require(src("OpenModel") == src("StackModel").replace(claim, "") and
            claim in src("StackModel"), "model minus client answer")
    require(src("OpenProvider") == src("StackProvider").replace("StackModel","OpenModel"), "provider site")
    require(src("OpenWitness") == src("StackWitness").replace("import StackModel\n", "").replace(
            ".normal answer", f".normal {answer}"), "witness site")
    require(src("OpenOutcome") == src("StackOutcome").replace("StackLink","OpenLink").replace(
            "StackWitness","OpenWitness"), "classification site")
    require(src("OpenLink") == "import StackProgram\n" + src("StackLink").replace("import Stack","import Open").replace(
            "Theseus.Framework.FiniteLink", "EntryLink").replace("with caller", "with caller entry entryBody"),
            "link site")
    client = src("StackClient").replace("StackProgram","OpenEntry").replace("StackModel","OpenModel").replace(
        "Theseus.Framework.FiniteClient","ParametricClient").replace("set_option", claim + "set_option")
    require(src("OpenClient") == client.replace("theorem caller (publicAPI : Interface api program)",
        'open scoped Theseus.Framework.Finite.Parametric in\ntheorem caller {p : Program}\n'
        '    (entry : initial p = .live [.exec entryBody, .endCall "main" .int] [] {})\n'
        '    (publicAPI : Interface api p)').replace("VerifiedMain program", "VerifiedMain p"), "client site")


def surface(clean, roles):
    # Retain the earlier exact registration inventory on inherited inputs.
    # The new fixture's scoped cpp_main rule and activation are both inputs.
    visible = roles["EntryAudit"] | roles["Main"]
    checks = {
        "OpenModel": ["deriving DecidableEq"],
        "OpenClient": ["set_option maxHeartbeats 25000000 in", "open scoped Theseus.Framework.Finite.Parametric in"],
        "OpenProvider": ["set_option maxHeartbeats 25000000 in"],
        "OpenWitness": ["set_option maxHeartbeats 25000000 in", "set_option maxRecDepth 8192 in"],
        "OpenAudit": ["set_option maxHeartbeats 16000000 in", "run_cmd Lean.Elab.Command.liftCoreM do"],
        "EntryAudit": ["set_option maxRecDepth 8192", "set_option maxHeartbeats 5000000 in",
                       "run_cmd Lean.Elab.Command.liftCoreM do"],
        "OpenClientControls": ["open scoped Theseus.Framework.Finite.Parametric in"],
        "EntryLink": ['macro "cpp_finite_link " lib:term:arg " with " client:term:arg " entry " stmt:term:arg : tactic =>'],
        "FiniteOutcome": ['macro "cpp_finite_outcome " cert:term:arg " with " seen:term:arg : tactic =>'],
        "ParametricClient": ["scoped macro_rules"],
    }
    hits = {}
    for name in [*SELECTED, "FiniteOutcome"]:
        f = path(name)
        found = [s.strip() for s in clean[f].splitlines() if re.match(
            r"^\s*(?:@\[|open scoped |(?:(?:local|scoped|private) )?(?:attribute|instance|initialize|"
            r"builtin_initialize|macro|macro_rules|syntax|elab|elab_rules|run_cmd|run_meta|deriving|local bi|set_option)\b)", s)]
        require(found == checks.get(name, []), "registration " + name)
        if found:
            hits[name] = found
    for f in sorted(visible):
        if f in {path(m) for m in POSITIVE + CONTROLS + ["EntryAudit"]} or f.startswith("@"):
            continue
        source = clean[f]
        if f == path("ProjectEntry"):
            require(source.count("BitStack") == 2 and
                    "IO.ofExcept (projectBody BitStack.program)" in source and
                    'IO.println "def BitStack.entryBody : Theseus.Stmt :="' in source and
                    "IO.println (repr entry).pretty" in source, "projection adapter")
            source = source.replace("BitStack.", "")
        require(not re.search(r"BitStack|stack\.hpp|stack_(?:open|close|size|pop)|push_(?:zero|one)", source, re.I)
                and not re.search("20120111|21020111",source.replace("_","")), "library marker " + f)
    for m, names in [("ParametricClient", []), ("EntryLink", ["mainFn", "ExactEntry", "Certified.project"]),
                     ("ProjectEntry", ["projectBody","main"]), ("FiniteOutcome", ["onlyWitnessed"])]:
        declarations = re.findall(r"^(?:private )?(?:def|theorem|lemma|axiom|example|structure) (\S+)", clean[path(m)], re.M)
        require(declarations == names, "helper inventory " + m)
    require("case entry => assumption" in clean[path("ParametricClient")] and
            "p.funcs = h.funcs ++ [mainFn body]" in clean[path("EntryLink")] and
            'p.funcs.filter (·.name == "main") = [mainFn body]' in clean[path("EntryLink")] and
            "Certified.link full ln library (client selected.dispatch)" in clean[path("EntryLink")],
            "entry proof")
    audit = clean[path("OpenAudit")]
    require(audit.count("#print axioms ") == 19 and "checkScope env modules" in audit and
            all("checkPass env [``" + name + "]" in audit
                for name in ["operations","caller","linked","witness","classified"]),
            "audit coverage")
    downstream = clean[path("EntryAudit")]
    results = ["projected", "duplicateRejected", "noEntry", "badSignature"]
    require(re.findall(r"^theorem (\w+) ", downstream, re.M) == results ==
            re.findall(r"^#print axioms (\w+)$", downstream, re.M) and
            re.findall(r"projectBody (\w+) = (.*?) := rfl", downstream) == [
                ("program", ".ok entryBody"), ("duplicate", '.error "expected a unique main"'),
                ("header", '.error "expected a unique main"'),
                ("changedType", '.error "expected a standalone integer entry"')] and
            "mainFn entryBody with result := .bool" in downstream, "entry audit checks")
    require(all(anchor in downstream for anchor in [
        "let independent := [``caller,``operations,``linked,``witness,``classified]",
        "checkPass env independent [``projectBody,``_root_.main,`BitStack.EntryAudit] []",
        "checkPass env [``projected,``duplicateRejected,``noEntry,``badSignature] independent",
        "[``projectBody,``program,``entryBody,``duplicate,``header]",
        "checkParts env [`ProjectEntry] (independent ++ [``entryBody,``api,``answer,``header])",
        "[``program,``projectBody,``_root_.main]"]), "entry audit exclusions")
    return hits


def partition(old, sites, words, core):
    engine = old["FINITE"] + ["FiniteOutcome"]
    require(set(sites) == set(SELECTED + engine + PREVIOUS), "module coverage")
    roles, ledger, tasks = {}, {}, []
    for m, spans in sites.items():
        f, start, costs = path(m), 1, []
        roles[m] = set()
        for spec in spans.split():
            stop, tag, site = spec.split(":")
            stop, cat = int(stop), old["CATS"][tag]
            require(start <= stop <= len(words[f]), "range " + m)
            if cat in core:
                costs.append(dict(path=f, lines=[start,stop], category=core[cat]))
            for i in range(start,stop+1):
                roles[m].add((f,i))
                ledger[f,i] = cat, m, site, words[f][i-1]
            start = stop + 1
        require(start == len(words[f])+1, "unpriced tail " + m)
        tasks.append(dict(id=m, corpus="comparison", family="stack", kind="module",
                          capability="automatic", cost=costs))
    for m, n, cat, site in [
        ("OpenClient",11,"hint","scope"), ("ParametricClient",8,"adapter","entry"),
        ("ProjectEntry",7,"adapter","projection"), ("ProjectEntry",16,"adapter","emitter"),
        ("EntryLink",25,"adapter","link"), ("EntryLink",27,"adapter","macro"),
        ("EntryAudit",13,"proof","projected"), ("EntryAudit",21,"model","signature"),
        ("EntryAudit",31,"hint","limits"), ("EntryAudit",38,"audit","scope"),
        ("FiniteOutcome",12,"proof","outcome"), ("FiniteOutcome",14,"adapter","macro")]:
        require(ledger[path(m),n][:3] == (cat,m,site), "missed support " + m)
    return engine, roles, ledger, tasks


def report(directory, projected):
    old, text, book = load(directory, projected)
    meter = runpy.run_path(str(ROOT / old["METER"]))
    prices = runpy.run_path(str(ROOT / old["PRICES"]))
    clean = {f:meter["strip_comments"](s, ".lean") for f,s in text.items() if f.endswith(".lean")}
    oldset = {s.split("  ")[1] for s in text["verification/deterministic/finite-cost/inputs.sha256"].splitlines()}
    inherited = old["surface"]({f:s for f,s in clean.items() if f in oldset})
    table = projection(text)
    inputs(text, table["answer"])
    graph = closure(clean)
    reg = surface(clean, graph)
    words = {f:[len(meter["WORD"].findall(line)) for line in s.splitlines()] for f,s in clean.items()}
    sites = {m:v for m,v in json.loads(text[old["SITES"]]).items() if m in old["FINITE"] + PREVIOUS}
    sites.update(json.loads(text[SITES]))
    core = prices["CORE"]
    engine, roles, ledger, tasks = partition(old, sites, words, core)
    for m,(role,invocation) in INVOCATIONS.items():
        f = path(m)
        line, = [i for i,s in enumerate(clean[f].splitlines(),1) if s.strip() == invocation]
        require(ledger[f,line][:3] == ("adapter",m,role), "uncharged invocation " + m)

    price = lambda lines: prices["price"](ledger, lines)
    group = lambda names: price(set.union(*(roles[n] for n in names)))
    totals = meter["effort"](dict(files=book,tasks=tasks,shared=[],baseline="development"), ROOT)
    for m, billed in {**totals["tasks"], "union":totals["combined"]}.items():
        selected = price(ledger if m == "union" else roles[m])
        require(billed == {core.get(k,k):v for k,v in selected.items()
                           if k in core or k in ("authored","mechanical")}, "meter " + m)

    def size(files):
        return dict(files=len(files), lines=sum(len(words[f]) for f in files),
                    tokens=sum(sum(words[f]) for f in files), bytes=sum(len(text[f].encode()) for f in files))

    generated = old["NATIVE"] | {ENTRY}
    p, c = (graph[m] - generated for m in ("OpenProvider", "OpenClient"))
    proof = graph["OpenOutcome"] | graph["ProjectEntry"]
    full = graph["EntryAudit"] | graph["Main"]
    legacy = {name: meter["explicit_invocation"](text[path(name)], "BitStack." + target, kind)
              for name,target,kind in [("OpenProvider","operations","body"),("OpenClient","caller","client")]}
    scopes = dict(provider=p, client=c, overlap=p&c, addProvider=p-c, addClient=c-p, union=p|c,
                  positiveProject=proof-generated, allProject=full-generated, generated=generated,
                  projected={ENTRY}, auditAndControls=graph["EntryAudit"]-proof,
                  projectBeforeEntryAudit=full-generated-{path("EntryAudit")})
    return dict(schema="theseus.finite-open/1", acceptance=False, firstAttempt=None, inventory=PIN,
                sourceOnly=True, legacyRecognition=legacy, projection=table, previousInventory=old["PIN"], imports={m:sorted(v)
                for m,v in graph.items()}, registrations=reg, inheritedRegistrationDigest=old["REGISTRATIONS"],
                inheritedRegistrationLines=sum(map(len,inherited.values())), calls=INVOCATIONS,
                positive=group(POSITIVE), adapters=group(ADAPTERS), engine=group(engine),
                positiveWithSupport=group(POSITIVE+ADAPTERS+engine), controls=group(CONTROLS[:2]),
                audit=group(CONTROLS[2:]), entryAudit=group(["EntryAudit"]),
                beforeEntryAudit=group(PRIOR+engine), allReviewed=group(SELECTED+engine),
                previousPositiveWithSupport=group(PREVIOUS+engine),
                sites={m:{tag:price({k for k in keys if ledger[k][2]==tag})
                    for tag in sorted({ledger[k][2] for k in keys})} for m,keys in roles.items()},
                modules={m:price(keys) for m,keys in roles.items()}, scopes={k:size(v) for k,v in scopes.items()})


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("translations", type=Path)
    parser.add_argument("entry", type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.translations, args.entry), sort_keys=True, indent=2))
