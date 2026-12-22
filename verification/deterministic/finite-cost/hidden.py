"""Price the public hidden-representation stack. Run from the checkout root."""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

ROOT = Path.cwd()
HERE = ROOT / "verification/deterministic/finite-cost"
HIDDEN = "tests/framework/finite-hidden/"
ROWS = "tests/framework/finite-rows/"
PUBLIC = "Theseus/Framework/PublicEntry.lean"
READERS = {
    "open.py": "03573404b976df23f846fc2943bef799da9a679e2b2df4a9875b945f2eba80fc",
    "public_cost.py": "27a9194164e80f18dd19ce7f6a99cb5c72ff277ed655918097c5356ca120e511",
    "rows.py": "9d26696a1227c677155563fb096752fd95b13db2551e3562bec4f2d7793c4874",
}
PIN = "d4d2af932ca6046e684344cfb5916b3eeb8f023ab85339e6e9c46bebcaf8a103"
USER = ["StackContract", "StackRepresentation", "StackLibrary", "StackConsumer", "HiddenLink", "HiddenOutcome"]
NEW = ["HiddenTable", "HiddenClient", "HiddenInstall"]
EXTENSION = ["HiddenSequences"]
CHECKS = ["StackIsolation", "HiddenControls", "StackCalls", "HiddenAudit"]
JOINT = ["LiveCalls", "ClientRows", "ProviderRows", "LiveInstall", "LinkedRows"]
LANES = USER + NEW + EXTENSION + CHECKS

# Inclusive end, finite-cost category and role, beginning at physical line one.
SITES = {
    "StackContract": "5:S:setup 10:M:alphabet 15:M:bit 21:C:transition 22:C:interface 23:R:raw "
                     "26:C:create 27:M:alphabet 33:C:dispatch 36:C:release 37:S:setup",
    "StackRepresentation": "5:S:setup 9:R:encoding 12:I:domain 14:R:installation 15:S:setup",
    "StackConsumer": "7:S:setup 9:C:answer 10:H:limits 13:C:caller 14:T:caller 16:S:setup",
    "StackLibrary": "7:S:setup 8:H:limits 9:C:provider 10:T:provider 12:S:setup",
    "HiddenLink": "8:S:setup 9:C:link 10:T:link 12:S:setup",
    "HiddenOutcome": "7:S:setup 8:C:outcome 9:T:outcome 11:S:setup",
    "HiddenTable": "6:S:setup 18:C:interface 20:S:setup 24:T:install 28:C:hidden 30:C:unpack "
                   "33:P:unpack 35:C:pack 37:P:pack 38:S:setup",
    "HiddenClient": "10:S:setup 14:T:next 35:T:apply 46:T:resolve 61:T:compact 91:T:commands 106:T:macro 107:S:setup",
    "HiddenInstall": "7:S:setup 15:C:link 18:T:link 25:T:macro 26:S:setup",
    "HiddenSequences": "10:S:setup 24:M:trace 32:L:projection 35:S:setup 45:C:sequence "
                       "48:C:publish 56:P:publish 57:S:setup",
    "StackIsolation": "5:S:setup 17:Z:scope 31:P:entry 38:M:mutation 39:H:limits 42:C:counterfactual "
                      "43:T:counterfactual 45:S:setup",
    "HiddenControls": "6:S:setup 10:M:duplicate 16:P:duplicate 21:P:dropped 26:P:omitted 30:P:order "
                      "33:P:collision 38:M:unbounded 43:P:unbounded 46:M:missing 51:P:missing "
                      "57:P:arithmetic 64:P:counterfactual 65:S:setup",
    "StackCalls": "6:S:setup 102:Z:edges 103:H:limits 133:Z:caller 134:H:limits 136:Z:inspect 137:S:setup",
    "HiddenAudit": "11:S:setup 36:Z:axioms 62:Z:scope 63:H:limits 128:Z:dependencies 129:S:setup",
    "LiveCalls": "7:S:setup 102:Z:edges 103:H:limits 130:Z:caller 131:S:setup",
    "ClientRows": "6:S:setup 8:Z:caller 9:S:setup",
    "ProviderRows": "8:S:setup 107:Z:routes 117:Z:inspect 137:Z:controls 138:H:limits 140:Z:open 141:S:setup",
    "LiveInstall": "14:S:setup 103:Z:edges 105:H:limits 127:Z:inspect 128:S:setup",
    "LinkedRows": "10:S:setup 12:Z:installed 13:H:limits 15:Z:hidden 17:C:sameAnswer 20:P:sameAnswer "
                  "21:H:limits 29:Z:dependencies 30:S:setup",
}
COMMANDS = {
    "StackLibrary": ("provider", "cpp_verify finite using link"),
    "StackConsumer": ("caller", "cpp_hidden_client using publicAPI"),
    "HiddenLink": ("link", "cpp_install_hidden operations with caller [contract, states, encode] entry entryBody"),
    "HiddenOutcome": ("outcome", "cpp_finite_outcome linked with witness"),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def file(m):
    if m == "PublicEntry":
        return PUBLIC
    return (ROWS if m in JOINT else HIDDEN) + m + ".lean"


def inventory(paths):
    lines = "".join(f"{paths[f]}  {f}\n" for f in sorted(paths))
    return sha256(lines.encode()).hexdigest()


def load(native, entry):
    for name, digest in READERS.items():
        require(sha256((HERE / name).read_bytes()).hexdigest() == digest, "reader " + name)
    previous = runpy.run_path(str(HERE / "open.py"))
    public = runpy.run_path(str(HERE / "public_cost.py"))
    base, text, book = previous["load"](native, entry)
    additions = {}
    require({p.relative_to(ROOT).as_posix() for p in (ROOT / HIDDEN).rglob("*.lean")} ==
            {file(m) for m in LANES}, "hidden roster")
    for m in LANES + JOINT + ["PublicEntry"]:
        path = file(m)
        require(path not in text, "double charge " + path)
        raw = public["read"](ROOT / path)
        additions[path] = sha256(raw).hexdigest()
        text[path] = raw.decode()
    require(inventory(additions) == PIN, "changed hidden inventory")
    pin, entry_sites = public["ADDED"][PUBLIC]
    require(additions[PUBLIC] == pin, "public entry")
    return previous, public, base, text, book | additions, dict(SITES, PublicEntry=entry_sites)


def closure(clean, earlier):
    flat = ("@", HIDDEN, ROWS, "tests/framework/finite-open/")
    modules = {}
    for f in clean:
        if f.startswith(("tests/framework/finite/", "tests/framework/finite-automatic/")):
            continue
        name = Path(f.lstrip("@")).stem if f.startswith(flat) else f[:-5].replace("/", ".")
        require(name not in modules, "alias " + name)
        modules[name] = f

    @lru_cache(None)
    def visit(name):
        if name.split(".")[0] in {"Lean", "Iris", "Std"}:
            return set()
        require(name in modules, "unknown import " + name)
        path = modules[name]
        source = clean[path]
        deps = re.findall(r"^import ([\w.]+)[ \t]*$", source, re.M)
        require(len(set(deps)) == len(re.findall(r"^\s*(?:(?:private|public|meta) )?import\b", source, re.M)),
                "unsupported import " + name)
        return {path}.union(*(visit(d) for d in deps))

    graph = {m: visit(m) for m in LANES + JOINT + list(earlier)}
    require(all(set(paths) == graph[m] for m, paths in earlier.items()), "open closure")
    shared = {file("StackContract"), file("HiddenTable")}
    public = visit("Theseus.Framework.PublicEntry")
    consumer = graph["OpenClient"] - {modules[m] for m in ("OpenClient","OpenModel","ParametricClient")}
    library = graph["OpenProvider"] - {modules[m] for m in ("OpenProvider","OpenModel")}
    require(graph["HiddenTable"] == visit("Theseus.Framework.FiniteAPI") | {file("HiddenTable")}
            and graph["StackContract"] == graph["HiddenTable"] | {file("StackContract")}, "table inputs")
    require(graph["HiddenInstall"] == graph["HiddenTable"] | graph["EntryLink"] | public |
            {file("HiddenInstall")}, "installer visibility")
    require(graph["StackConsumer"] == consumer | shared | public | {file("StackConsumer"),file("HiddenClient")},
            "consumer visibility")
    require(graph["StackLibrary"] == library | shared | {file("StackLibrary"),file("StackRepresentation")},
            "provider visibility")
    require(graph["HiddenLink"] == graph["StackConsumer"] | graph["StackLibrary"] | graph["EntryLink"] |
            {file("HiddenInstall"),file("HiddenLink"),"@StackProgram.lean"}, "link scope")
    require(graph["HiddenOutcome"] == graph["HiddenLink"] | graph["OpenWitness"] |
            {file("HiddenOutcome"), "Theseus/Framework/FiniteOutcome.lean"}, "outcome scope")
    require(graph["StackIsolation"] == graph["StackConsumer"] | {file("StackIsolation")}, "control isolation")
    require(graph["HiddenSequences"] == visit("HiddenTable") | visit("Theseus.Framework.FiniteLink") |
            {file("HiddenSequences")}, "sequence visibility")
    require(graph["HiddenAudit"] == graph["HiddenOutcome"] | graph["HiddenSequences"] |
            visit("tests.framework.PackageScope") | {file(m) for m in CHECKS}, "downstream scope")
    require(re.findall(r"^import (\S+)$", clean[file("LinkedRows")], re.M) ==
            "ProjectEntry StackIsolation EntryAudit ClientRows ProviderRows LiveInstall HiddenAudit".split(),
            "joint inputs")
    require(graph["LinkedRows"] == graph["EntryAudit"] | graph["HiddenAudit"] | {file(m) for m in JOINT},
            "joint scope")
    return graph


def boundary(text, clean, table):
    original = text["tests/framework/finite-open/OpenModel.lean"].splitlines()
    api, rep = (text[file(m)].splitlines() for m in ["StackContract","StackRepresentation"])
    require(api[5:15] == original[5:15] and api[15:21] == original[19:25] and
            api[21:35] == ["def contract : Contract (List Bool) Command where",original[26],
                          *original[29:33],"  name := fun",*original[34:40],"  released := fun _ => 0"],
            "changed public contract")
    require(rep[5:9] == original[15:19] and rep[10].strip() == original[27].split(" := ")[1]
            and rep[12] == "def api := contract.install states encode", "changed representation")
    src = lambda m: clean[file(m)]
    require(f'def answer : Int := {table["outputs"]}\n' in src("StackConsumer") and
            "(publicAPI : Hidden contract p)" in src("StackConsumer") and
            "∃ states code, Interface (view.install states code) p" in src("HiddenTable") and
            "client start (Hidden.pack ops)" in src("HiddenInstall"), "public boundary")
    require(not re.search(r"\b(?:states|encode|operations|program|header|api)\b",
                          src("StackConsumer") + src("StackContract")), "exposed provider")
    for m in NEW + EXTENSION + ["PublicEntry"]:
        require(not re.search("BitStack|stack_|push_zero|push_one|20120111|20121111", src(m)), "specialization " + m)
    for m in USER + NEW + EXTENSION + ["PublicEntry"]:
        registrations = re.findall(r"^\s*(?:@\[|(?:(?:local|scoped|private) )?(?:attribute|instance|"
                                   r"initialize|builtin_initialize|macro|macro_rules|syntax|elab|elab_rules|"
                                   r"run_cmd|run_meta|deriving|local bi|set_option)\b)", src(m), re.M)
        expected = {"StackConsumer":["set_option"], "StackLibrary":["set_option"],
                    "StackContract":["deriving"], "HiddenClient":["elab","macro"],
                    "HiddenInstall":["macro"], "HiddenSequences":["local bi"],
                    "PublicEntry":["scoped macro_rules"]}
        require([line.strip() for line in registrations] == expected.get(m, []), "registration " + m)
    for name, anchor in [
        ("HiddenClient","(Sound.total (Table.sound $table) $op $allowed $s $valid).1"),
        ("HiddenSequences","exact installed.sequences xs ok"),
        ("StackIsolation","throwError \"implementation leak {decl}\""),
        ("StackIsolation","cpp_hidden_client using publicAPI"),
        ("HiddenControls","(assumingFull (p := program) rfl changed).only witness"),
        ("HiddenAudit","checkPass env [``caller] ([``program,``header,``states,``encode,``api,``operations,``linked,"),
        ("HiddenAudit","checkPass env [``Contract.Sequences] [``api,``states,``encode,``Provider,``Model,``Contract.install]"),
        ("LinkedRows","checkPass env [``sameAnswer] [] [``classified, ``Abstract.classified, ``witness]"),
        ("LinkedRows","checkPass env [``classified] [`BitStack.Abstract] [``linked, ``caller, ``operations]"),
        ("LinkedRows","[``classified, ``linked, ``caller, ``operations, ``api, ``answer]"),
        ("LinkedRows","[``Abstract.linked, ``Abstract.caller, ``Abstract.operations]"),
        ("LinkedRows","(Abstract.classified (.normal answer)).mp"),
        ("LinkedRows","((classified (.normal answer)).mpr rfl)")]:
        require(anchor in src(name), "audit " + name)
    # Both applications must reach the same row loop before the silent exit.
    checks, sep, after = src("ProviderRows").partition("    if !verbose then return")
    require(sep and all(x in checks for x in [
        "let .thmInfo provider ← getConstInfo operations",
        "let rows ← leaves (mkConst model) binders[0]! body 7 4",
        "rows.size == 36 && expected.size == rows.size",
        "for leaf in rows, row in expected do\n      matchRow binders[0]! binders[1]! (mkConst ``BitStack.header) leaf row",
        "let path ← route args[12]!", "unless path == row.route do throwError"]) and
        "run_meta inspect ``BitStack.operations ``BitStack.api true" in after and
        "run_meta ProviderRows.inspect ``Abstract.operations ``Abstract.api false" in src("LinkedRows"),
        "provider inspections")
    route = []
    for use in table["calls"]:
        r = table["rows"][use["row"]]
        field = r["effect"] if r["effect"] in ("create","release") else "step"
        route.append((field,r["operation"],str(r["before"]),str(r["after"]),str(r["reply"])))
    require(len(route) == 9 and len(table["rows"]) == 36, "cardinality")
    for mod in ("LiveCalls","StackCalls"):
        expected = re.findall(r'⟨``Table\.(\w+),\s+"(\w+)",\s+(\d+), (\d+), (\d+)⟩',src(mod))
        require(expected == route, "row transcript " + mod)


def partition(base, meter, prices, clean, book, sites):
    require(set(sites) == set(LANES + JOINT + ["PublicEntry"]), "site inventory")
    tasks, ledger, modules = [], {}, {}
    for m, specs in sites.items():
        path = file(m)
        lines = clean[path].splitlines()
        spans, costs, start = [], [], 1
        for spec in specs.split():
            stop, code, site = spec.split(":")
            stop, cat = int(stop), base["CATS"][code]
            require(start <= stop <= len(lines), "invalid span " + m)
            tokens = 0
            for i in range(start,stop+1):
                count = len(meter["WORD"].findall(lines[i-1]))
                ledger[path,i] = cat,m,site,count
                tokens += count
            spans.append([start,stop,cat,site,tokens])
            if cat in prices["CORE"]:
                costs.append(dict(path=path, lines=[start,stop], category=prices["CORE"][cat]))
            start = stop + 1
        require(start == len(lines)+1, "unpriced tail " + m)
        if m in COMMANDS:
            site, command = COMMANDS[m]
            ids = [i for i,s in enumerate(lines,1) if s.strip().startswith("cpp_")]
            require(len(ids) == 1 and lines[ids[0]-1].strip() == command and
                    ledger[path,ids[0]][:3] == ("adapter",m,site), "invocation " + m)
        if costs:
            tasks.append(dict(id=m,corpus="comparison",family="stack",kind="module",capability="automatic",cost=costs))
        modules[m] = dict(path=path,sha256=book[path],spans=spans,
                         price=prices["price"](ledger,[k for k in ledger if k[0] == path]))
    for m,i,cat,site in [
        ("StackContract",23,"representation","raw"), ("StackRepresentation",8,"representation","encoding"),
        ("StackRepresentation",11,"invariant","domain"), ("StackConsumer",8,"specification","answer"),
        ("HiddenClient",86,"adapter","commands"), ("StackCalls",114,"audit","caller"),
        ("HiddenSequences",54,"proof","publish"), ("LinkedRows",18,"proof","sameAnswer"),
        ("LinkedRows",14,"audit","hidden"), ("ProviderRows",115,"audit","inspect"),
        ("ProviderRows",139,"audit","open")]:
        require(ledger[file(m),i][:3] == (cat,m,site), "role " + m)
    require(set(sites) - {t["id"] for t in tasks} == {"ClientRows"}, "audit-only scope")
    checked = meter["effort"](dict(files=book, tasks=tasks, shared=[], baseline="development"),ROOT)
    for m, billed in {**checked["tasks"], "union": checked["combined"]}.items():
        price = prices["price"](ledger,ledger) if m == "union" else modules[m]["price"]
        core = prices["CORE"]
        require(billed == {core.get(k,k):v for k,v in price.items() if k in core or k in ("mechanical","authored")},
                "meter " + m)
    return modules


def report(native, entry):
    previous, public, base, text, book, sites = load(native, entry)
    old = previous["report"](native, entry)
    meter = runpy.run_path(str(ROOT / base["METER"]))
    prices = runpy.run_path(str(ROOT / base["PRICES"]))
    clean = {f:meter["strip_comments"](s, ".lean") for f,s in text.items() if f.endswith(".lean")}
    graph = closure(clean, old["imports"])
    table = runpy.run_path(str(HERE / "stack.py"))["review"](text)
    rows = runpy.run_path(str(HERE / "rows.py"))
    require(sorted(rows["CHECKS"]) == sorted(JOINT), "changed row checks")
    expected = [dict(index=r["id"], operation=r["operation"], route=rows["route"](r))
                for r in table["rows"]]
    boundary(text,clean,table)
    modules = partition(base,meter,prices,clean,book,sites)
    combine = public["combine"]
    costs = old["modules"] | {m:d["price"] for m,d in modules.items()}
    def group(names):
        require(len(names) == len(set(names)), "duplicate charge")
        return combine(*((1,costs[m]) for m in names))
    engine = base["FINITE"] + ["FiniteOutcome"]
    common = engine + ["EntryLink","ProjectEntry","OpenWitness"]
    removed = ["OpenModel","OpenProvider","OpenClient","OpenLink","OpenOutcome","ParametricClient"]
    added = USER + NEW + ["PublicEntry"]
    pos = common + added
    require(group(common + removed) == old["positiveWithSupport"], "old total")
    all_hidden = pos + EXTENSION + CHECKS
    joined = all_hidden + removed + previous["CONTROLS"] + ["EntryAudit"] + JOINT
    require({modules[m]["path"] if m in modules else previous["path"](m) for m in joined} ==
            {p for p in graph["LinkedRows"] if p.startswith(("tests/framework/finite-",
             "Theseus/Framework/Finite", PUBLIC))}, "joined coverage")

    def size(paths):
        return dict(files=len(paths),lines=sum(len(text[p].splitlines()) for p in paths),
                    tokens=sum(len(meter["WORD"].findall(clean[p] if p in clean else
                      meter["strip_comments"](text[p], Path(p).suffix))) for p in paths))
    generated = base["NATIVE"] | {previous["ENTRY"]}
    p,c = (graph[m]-generated for m in ["StackLibrary","StackConsumer"])
    scopes = dict(provider=p,consumer=c,overlap=p&c,union=p|c,addConsumer=c-p,addProvider=p-c,
                  positiveProject=(graph["HiddenOutcome"]|graph["ProjectEntry"])-generated,
                  hiddenWithCLI=(graph["HiddenAudit"]|graph["Main"]|graph["ProjectEntry"])-generated,
                  jointWithCLI=(graph["LinkedRows"]|graph["Main"])-generated,
                  extraJoint=graph["LinkedRows"]-(graph["EntryAudit"]|graph["HiddenAudit"]),
                  generated=generated, native=set(base["CPP"]))
    translations = {f: dict(size({f}), sha256=book[f]) for f in sorted(generated)}
    return dict(schema="theseus.finite-hidden/1",sourceOnly=True,acceptance=False,sharedDeduction=0,
                inventory=PIN,openInventory=old["inventory"],answer=table["outputs"],rowCount=len(table["rows"]),
                calls=table["calls"], expectedRows=expected,
                intervalColumns=["start","end","category","site","tokens"],
                translations=translations,addedModules=modules,
                imports={m:sorted(graph[m]) for m in LANES+JOINT},
                shared=group(common),removed=group(removed),added=group(added),engine=group(engine),
                hiddenMachinery=group(NEW),publicEntry=group(["PublicEntry"]),positive=group(USER+["OpenWitness"]),
                openPositive=old["positive"],openWithSupport=old["positiveWithSupport"],
                positiveWithSupport=group(pos), delta=combine((1, group(pos)), (-1,old["positiveWithSupport"])),
                sequences=group(EXTENSION),withSequences=group(pos+EXTENSION),controls=group(CHECKS[:2]),
                audit=group(CHECKS[2:]),hiddenReviewed=group(all_hidden),rowChecks=group(JOINT),
                jointReviewed=group(joined),scopes={k:size(v) for k,v in scopes.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("translations",type=Path)
    parser.add_argument("entry",type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.translations,args.entry),indent=2,sort_keys=True))
