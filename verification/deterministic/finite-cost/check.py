"""Static source inventory for the development stack. Supply a directory
with just the two required native translation inputs available by name."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PIN = "55db12c49c7f9256ed1b6b9141220791153bad0ced2f01671e5d64013a461e0c"
REGISTRATIONS = "b0fa4e6908d921358cb14272b713860557a3956a4326476d3ae4b4ec3b08fd21"
METER = "scripts/framework_measure.py"
PRICES = "verification/deterministic/applications/costs/spans.py"
SITES = "verification/deterministic/finite-cost/sites.json"
BASE = "tests/framework/finite/"
ENGINE = "Theseus/Framework/"
NATIVE = {"@StackHeader.lean", "@StackProgram.lean"}
CPP = [BASE + "stack.hpp", BASE + "client.cpp"]
POSITIVE = ["StackModel", "StackProvider", "StackClient", "StackLink", "StackWitness"]
TRIAL = POSITIVE + ["StackControls", "StackAudit"]
FINITE = ["Finite", "FiniteAPI", "FiniteSequence", "FiniteClient", "FiniteMode", "FiniteLink", "FiniteWitness"]
TACTICS = {
    "StackProvider": ("operations", "cpp_verify finite using link"),
    "StackClient": ("caller", "cpp_client finite using publicAPI"),
    "StackLink": ("linked", "cpp_finite_link operations with caller"),
    "StackWitness": ("witness", "cpp_finite_witness 1024"),
}
SIGNATURES = {
    "StackProvider": "{p : Program} (link : Header.Linked header p) : Provider api p",
    "StackClient": "(publicAPI : Interface api program) : VerifiedMain program (· = answer) (fun _ => False)",
    "StackLink": ": Certified api header program answer",
    "StackWitness": ": OutcomeOf program (.normal answer)",
}
HELPERS = {
    "Finite": "skipTail Ready done Ready.ret Ready.scope Ready.update Ready.branch quotient remainder "
              "Direct Direct.prove Direct.public",
    "FiniteAPI": "Model Model.keys Sound Judgment Table Interface Provider Provider.expose eachNil eachCons "
                 "Model.run Sound.invariant",
    "FiniteClient": "Model.select nextCall preserved outer commands",
    "FiniteLink": "Covers Sequences Certified Certified.link Certified.exactResult",
    "FiniteMode": "Ready.take Ready.pass",
    "FiniteSequence": "calls pushes Direct.enter Provider.prefix Model.program Model.results "
                      "Provider.lifecycle Provider.owned",
    "FiniteWitness": "",
    "StackModel": "Command bit encode transition api answer",
    "StackControls": "exactResult wrongOrder staleCodes noBound notClosed missing uncovered "
                     "zeroDivisor overflowingQuotient",
    "StackAudit": "",
    **{m: root for m, (root, _) in TACTICS.items()},
}
# Secondary views of already charged imports. Never add to the file union.
SUPPORT = {
    "selection": {"Logic/RefSpec": [(11, 12)], "Framework/Reference": [(25, 41)],
                  "Framework/Select": [(8, 11), (35, 36), (71, 77), (173, 180)]},
    "header": {"Header": [(10, 20), (24, 38)]},
    "client": {"Logic/MainMode": [(5, 7), (17, 25)], "Logic/SourceMode": [(11, 18)]},
    "adequacy": {"Logic/WP": [(149, 176)], "Logic/Normal": [(6, 19)]},
    "witness": {"Library/Execution": [(7, 25)]},
    "nativeImport": {"Frontend/Import": [(117, 159)]},
}
CATS = dict(S="setup", C="specification", M="model", R="representation", I="invariant",
            L="domain", P="proof", T="adapter", H="hint", Z="audit")


def require(value, why):
    if not value:
        raise ValueError(why)


def path(module):
    return (BASE if module.startswith("Stack") else ENGINE) + module + ".lean"


def load(folder):
    raw = (HERE / "inputs.sha256").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "unreviewed inventory")
    text, book = {}, {}
    for line in raw.decode().splitlines():
        digest, rel = line.split("  ")
        p = folder.absolute() / rel[1:] if rel in NATIVE else ROOT / rel
        require(rel not in text and p.resolve(strict=True) == p and p.is_file(), "source path " + rel)
        payload = p.read_bytes()
        require(sha256(payload).hexdigest() == digest, "source pin " + rel)
        text[rel], book[rel] = payload.decode(), digest
    fixture = {s.name for s in (ROOT / BASE).iterdir() if s.name != "README.md"}
    require(fixture == {s[len(BASE):] for s in text if s.startswith(BASE)}, "unreviewed fixture")
    return text, book


def graph(clean):
    files = {s for s in clean if s.endswith(".lean")}
    by_name = {(Path(f.lstrip("@")).stem if f.startswith((BASE, "@")) else
                f[:-5].replace("/", ".")): f for f in files}
    require(len(by_name) == len(files), "ambiguous module")
    deps, outside = {}, set()
    for name, f in by_name.items():
        found = re.findall(r"^import ([\w.]+)[ \t]*$", clean[f], re.M)
        require(len(found) == len(set(found)) == len(re.findall(r"^\s*(?:public |private )?import\b", clean[f], re.M)),
                "unsupported import in " + name)
        deps[name] = set(found) & by_name.keys()
        outside.update(set(found) - deps[name])
    require(all(n.split(".")[0] in ("Lean", "Std", "Iris") for n in outside), "unknown project import")

    def closure(start):
        names, pending = set(), [start]
        while pending:
            name = pending.pop()
            if name not in names:
                names.add(name)
                pending.extend(deps[name])
        return {by_name[n] for n in names}

    roots = {m: closure(m) for m in [*TRIAL, "Main"]}
    require(roots["StackAudit"] | roots["Main"] == files, "unreachable imports")
    for root, allowed, translation in [
        ("StackProvider", {"StackModel", "StackProvider"}, "@StackHeader.lean"),
        ("StackClient", {"StackModel", "StackClient"}, "@StackProgram.lean"),
        ("StackWitness", {"StackModel", "StackWitness"}, "@StackProgram.lean"),
    ]:
        visible = {f for f in roots[root] if f.startswith((BASE, "@"))}
        require(visible == {path(k) for k in allowed} | {translation}, "role imports " + root)
        modes = {"StackProvider": ["FiniteMode", "FiniteSequence"], "StackClient": ["FiniteClient"],
                 "StackWitness": ["FiniteWitness"]}[root]
        require(roots[root] & {path(k) for k in FINITE} ==
                {path(k) for k in ["Finite", "FiniteAPI", *modes]}, "finite imports " + root)
    return roots, sorted(outside)


def surface(clean):
    for m, (root, proof) in TACTICS.items():
        src = clean[path(m)]
        # One theorem, with its complete proof and no trailing helper.
        pre, sep, body = src.partition("theorem " + root + " ")
        require(sep and all(not s or re.fullmatch(r"(?:import|namespace|open|set_option) [\w. ]+", s)
                for s in map(str.strip, pre.splitlines())), "hidden helper " + m)
        statement, sep, tail = body.partition(":= by")
        require(sep and statement.split() == SIGNATURES[m].split()
                and tail.split() == (proof + " end BitStack").split(), "proof site " + m)
    model = clean[path("StackModel")]
    require(not re.search(r"\b(by|theorem|lemma|axiom|example|sorry|admit)\b", model), "model helper")
    for m, names in HELPERS.items():
        headers = re.findall(r"^(?:private )?(?:def|theorem|lemma|axiom|inductive|abbrev|structure) ([\w.]+)",
                             clean[path(m)], re.M)
        require(headers == names.split(), "changed helper inventory " + m)
    audit = clean[path("StackAudit")]
    require(re.findall(r"^#print axioms (\S+)$", audit, re.M) == [
        "operations", "caller", "linked", "witness", "exactResult", "wrongOrder", "staleCodes",
        "notClosed", "uncovered", "Provider.owned", "Provider.prefix", "Sound.invariant"], "audit roots")
    require("linked.exactResult witness o" in clean[path("StackControls")], "exact result site")
    marker = re.compile(r"BitStack|Stack(?:Provider|Client|Model|Program|Header|Link|Witness)|stack\.hpp|"
                        r"stack_(?:open|pop|close|size)|push_(?:zero|one)|20120111|21020111", re.I)
    registrations = {}
    for f in sorted(clean):
        if not f.endswith(".lean") or f in NATIVE:
            continue
        src = clean[f]
        if not f.startswith(BASE):
            require(not marker.search(src) and not re.search(r"20_?120_?111", src), "stack marker " + f)
        hits = [[i, t.strip()] for i, t in enumerate(src.splitlines(), 1) if re.match(
            r"^\s*(?:@\[|(?:(?:local|scoped|private) )?(?:attribute|instance|initialize|builtin_initialize|"
            r"macro|macro_rules|syntax|elab|elab_rules|run_cmd|run_meta|deriving|local bi|set_option)\b)", t)]
        if hits:
            registrations[f] = hits
    encoded = json.dumps(registrations, sort_keys=True, separators=(",", ":")).encode()
    require(sha256(encoded).hexdigest() == REGISTRATIONS, "changed registration inventory")
    return registrations


def partition(sites, text, words, core):
    data, roles, entries = {}, {}, []
    require(set(sites) == set(TRIAL + FINITE), "missing charged module")
    for name, intervals in sites.items():
        f = path(name)
        start, costs = 1, []
        roles[name] = set()
        for entry in intervals.split():
            end, code, site = entry.split(":")
            end, kind = int(end), CATS[code]
            require(start <= end <= len(words[f]), "line range " + name)
            if kind in core:
                costs.append(dict(path=f, lines=[start, end], category=core[kind]))
            for n in range(start, end+1):
                data[f, n] = kind, name, site, words[f][n-1]
                roles[name].add((f, n))
            start = end + 1
        require(start == len(words[f])+1, "unpriced tail " + name)
        entries.append(dict(id=name, corpus="comparison", family="stack", kind="module",
                            capability="automatic", cost=costs))
    for name, (root, proof) in TACTICS.items():
        f = path(name)
        target, = [n for n, line in enumerate(text[f].splitlines(), 1) if line.strip() == proof]
        role = {"operations": "provider", "linked": "link"}.get(root, root)
        require(data[f, target][:3] == ("adapter", name, role), "omitted invocation charge " + root)
    return data, roles, entries


def report(folder):
    text, book = load(folder)
    meter = runpy.run_path(str(ROOT / METER))
    prices = runpy.run_path(str(ROOT / PRICES))
    clean = {f: meter["strip_comments"](t, Path(f).suffix) for f, t in text.items()
             if f.endswith((".lean", ".cpp", ".hpp"))}
    roots, external = graph(clean)
    reg = surface(clean)
    linked = runpy.run_path(str(HERE / "stack.py"))["review"](text)
    words = {f: [len(meter["WORD"].findall(line)) for line in t.split("\n")[:len(text[f].splitlines())]]
             for f, t in clean.items()}
    core = prices["CORE"]
    data, roles, tasks = partition(json.loads(text[SITES]), text, words, core)
    price = lambda selection: prices["price"](data, selection)
    subtotal = lambda names: price(set.union(*(roles[n] for n in names)))
    cross = meter["effort"](dict(tasks=tasks, shared=[], files=book, baseline="development"), ROOT)
    for k, billed in {**cross["tasks"], "union": cross["combined"]}.items():
        selected = price(data if k == "union" else roles[k])
        require(billed == {core.get(k, k): v for k, v in selected.items()
                           if k in core or k in ("mechanical", "authored")}, "meter " + k)

    def lexical(files):
        return dict(files=len(files), lines=sum(len(words[f]) for f in files),
                    tokens=sum(sum(words[f]) for f in files), bytes=sum(len(text[f].encode()) for f in files))

    direct, engine = {path(m) for m in TRIAL}, {path(m) for m in FINITE}
    proof, cli = roots["StackAudit"] - NATIVE, roots["Main"]
    groups = dict(fixture=direct, finiteEngine=engine, otherProof=proof-direct-engine,
                  cliOnly=cli-proof, cliProofOverlap=cli & proof, allProjectLean=proof | cli,
                  generated=NATIVE, cpp=CPP)
    subsets = {}
    for label, spans in SUPPORT.items():
        selection = {(f"Theseus/{mod}.lean", n) for mod, ranges in spans.items()
                     for a, b in ranges for n in range(a, b+1)}
        subsets[label] = dict(lines=len(selection), tokens=sum(words[f][n-1] for f, n in selection))
    header = words[CPP[0]]
    start = 0
    for m in linked["methods"]:
        end = text[CPP[0]].splitlines().index("}", m["headerLine"]) + 1
        m["cpp"] = dict(lines=end-start, tokens=sum(header[start:end]))
        start = end
    require(start == len(header), "unpriced header tail")
    p, c = roots["StackProvider"]-NATIVE, roots["StackClient"]-NATIVE
    pair = dict(provider=lexical(p), client=lexical(c), common=lexical(p & c),
                addProvider=lexical(p-c), addClient=lexical(c-p), union=lexical(p | c))
    sh = text[BASE + "check.sh"].splitlines()
    shell = lambda start, end: dict(lines=end-start+1, tokens=sum(len(meter["WORD"].findall(s))
                                 for s in sh[start-1:end] if not s.lstrip().startswith("#")))
    legacy = {m: meter["explicit_invocation"](text[path(m)], "BitStack." + TACTICS[m][0], kind)
              for m, kind in [("StackProvider", "body"), ("StackClient", "client")]}
    tooling = {}
    for f in (ROOT / METER, ROOT / PRICES, HERE / "check.py", HERE / "stack.py", HERE / "test.py"):
        raw = f.read_text()
        tooling[str(f.relative_to(ROOT))] = dict(lines=len(raw.splitlines()),
            tokens=len(meter["WORD"].findall(meter["strip_comments"](raw, ".py"))))
    return dict(schema="theseus.finite-cost/1", acceptance=False, firstAttempt=None, sourceOnly=True,
        inventory=PIN, table=linked, sites={m: {tag: price({x for x in keys if data[x][2] == tag})
            for tag in sorted({data[x][2] for x in keys})} for m, keys in roles.items()},
        calls={k: dict(root=v[0], tactic=v[1]) for k, v in TACTICS.items()}, legacyRecognition=legacy,
        modules={m: price(lines) for m, lines in roles.items()}, positive=subtotal(POSITIVE),
        allFixture=subtotal(TRIAL), finiteEngine=subtotal(FINITE), allReviewed=price(data),
        positiveWithEngine=subtotal(POSITIVE + FINITE), supportSlices=subsets,
        pair=pair, imports={m: dict(charged=lexical(fs-NATIVE), visible=sorted(fs)) for m, fs in roots.items()},
        externalImports=external, registrationLines=reg, declarations=HELPERS, pricingTools=tooling,
        scopes={k: lexical(v) for k, v in groups.items()},
        files={f: lexical([f]) for f in sorted(words)}, runner=dict(setup=shell(1, 12), translation=shell(13, 16),
                   compilation=shell(17, 33), auditAndReplay=shell(34, 37)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("translations", type=Path)
    print(json.dumps(report(parser.parse_args().translations), sort_keys=True, indent=2))
