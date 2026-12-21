"""Phase 2 source inventory. Read pinned public source only, without building or replaying."""
import ast
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LIB = "Theseus/Library/"
TEST = "tests/framework/views/"
FW = "Theseus/Framework/"
BASE = "verification/deterministic/"
SUB = BASE + "pair/substitution-cost/"
METER = "scripts/framework_measure.py"
PRICE = BASE + "applications/costs/spans.py"
MAP = BASE + "view-cost/sites.json"
PLAN = BASE + "matrix/plan.json"
TRUST = {
    METER: "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    PRICE: "e2b027feb5331c615703dfc71eac3f63a645749c43054f3dab6ab1bd89d7ad71",
    SUB + "charges.py": "88838f00cfe0796c16a383677bfa1b50feece8bb1a5a1fe5c00d2296505881f1",
    SUB + "inputs.sha256": "cb8ba49d961de244fc3b483cc7ed3bc7285f300f03e4b917ef1b8e790bdc5e8b",
    MAP: "a002ca67f811b789a27fe0eb516e15c071b452d6bf1e574408f28841e2fe86aa",
}
CATS = dict(S="setup", C="specification", R="representation", M="model", I="invariant",
            L="domain", P="proof", T="adapter", H="hint", Z="audit")
CASES = {"Queue": "hbwg", "Unique": "hbg"}
ROUTES = dict(h="handwritten", b="bundle", w="wrapped", g="generated")
CALL = {"callerA", "linkA", "callerB", "linkB", "catchB", "callers"}
SITES = {
    "Queue": ["construct", "push", "pop", "size", "destroy", "full", "empty", "bothWrites"],
    "Unique": ["empty", "adopt", "move", "assign", "self", "release", "reset", "get",
               "destroy", "assignment", "transfer", "registration"],
}
SHARED = {"setup", "install", "shared", "description", "laws", "overrides"}
CLOSURE = (LIB + "Queue/", LIB + "Unique/", LIB + "QueueAPI.", LIB + "QueueArithmetic.",
           LIB + "QueueModel.", FW + "Wrapped.", FW + "Structural.", FW + "Automatic/")
PINS = HERE / "inputs.sha256"
SUPPLEMENTS = {
    "witness": [LIB + f for f in ("Queue/Witness.lean", "Unique/Witness.lean", "Unique/EventWitness.lean")],
    "concreteOutcome": [LIB + f + "/Results.lean" for f in CASES],
    "audit": [TEST + "ViewsAudit.lean", TEST + "MatchAudit.lean", "tests/framework/KernelDeps.lean"],
    "matchingEngines": [FW + "SpatialPlan.lean", FW + "Refinement.lean"],
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def path(family, mod):
    return (TEST if mod.startswith("@") else LIB + family + "/") + mod.removeprefix("@") + ".lean"


def checked(rel):
    require(not Path(rel).is_absolute() and Path(rel).as_posix() == rel and ".." not in Path(rel).parts,
            "noncanonical path")
    f = ROOT / rel
    require(f.resolve(strict=True) == f and f.is_file() and f.is_relative_to(ROOT), "bad file " + rel)
    return f.read_bytes()


def pins(text):
    result = {}
    for line in text.splitlines():
        pin, rel = line.split("  ")
        require(rel not in result and sha256(checked(rel)).hexdigest() == pin, "stale or duplicate " + rel)
        result[rel] = pin
    return result


def load():
    raw = PINS.read_bytes()
    require(sha256(raw).hexdigest() == "72b7dd072aa62512c964a3f3d147c797f2e4c00c1a63afcc60392693710633e9",
            "unreviewed inventory")
    book = pins(raw.decode())
    require(TRUST.items() <= book.items(), "unreviewed assignment or policy")
    meter, price = (runpy.run_path(str(ROOT / p)) for p in (METER, PRICE))
    rows = json.loads(checked(PLAN))["rows"]
    for key in ("views", "adapter"):
        row, = [r for r in rows if r["id"] == key]
        require(row["phase"] == 2 and row["applications"][:2] == ["queue", "unique"]
                and row["arms"] == ["handwritten", "bundles", "generated"], "matrix drift")
    return book, meter, price


def partition(family, splits, words):
    data, ranges = {}, []
    for mod, rows in splits.items():
        f = path(family, mod)
        lo = 1
        for item in rows.split():
            end, mask, cat, site = item.split(":")
            hi = int(end)
            allowed = CASES[family]
            mask = allowed if mask == "*" else mask
            require(mask == "x" or mask and mask == "".join(c for c in allowed if c in mask), "arm")
            require(lo <= hi <= len(words[f]) and cat in CATS, "range " + f)
            if mask != "x":
                require(site in CALL | SHARED | set(SITES[family]) and cat != "Z", "site")
                require("h" not in mask or site not in CALL | {"install"}, "unbundled caller")
            for i in range(lo, hi + 1):
                data[f, i] = CATS[cat], mask, site, words[f][i-1]
            ranges.append((f, lo, hi, CATS[cat]))
            lo = hi + 1
        require(lo == len(words[f])+1, "unassigned tail " + f)
    return data, ranges


def anchor(data, family, text):
    def expect(mod, needle, site, mask):
        f = path(family, mod)
        found = [n for n, s in enumerate(text[f].splitlines(), 1) if needle in s]
        require(len(found) == 1 and data[f, found[0]][1:3] == (mask, site), "misassigned " + needle)
    queue = family == "Queue"
    if queue:
        expect("Calls", "theorem push_full", "full", "hbwg")
        expect("Methods", "pop_empty link", "empty", "hbwg")
        expect("Methods", "theorem size_certified", "size", "hbwg")
        expect("Implementation", "theorem certified", "install", "wg")
        expect("@QueueDescription", "def generated ", "overrides", "g")
    else:
        expect("Unwind", "theorem read_throw", "catchB", "bg")
        expect("MoveMethods", "theorem assign_spec", "assign", "hbg")
        expect("MoveMethods", "theorem self_spec", "self", "hbg")
        expect("Methods", "theorem get_spec", "get", "hbg")
        expect("@Unique", "def registration", "registration", "g")
        expect("@Unique", "theorem movePair", "movePair", "x")
    for letter, n in zip("AB", (0 if queue else 42, 20)):
        endpoint = ("client" if queue else "program") + letter
        for mask, mod in [("b", "Link"), ("g", "@QueueDescription" if queue else "@Unique")] + (
                [("w", "@Queue")] if queue else []):
            expect(mod, f"{endpoint} (· = {n}) (fun _ => False)", "link" + letter, mask)
            method = f"Client{letter}.caller rfl" if queue else f"Client.caller{letter} entry{letter}"
            expect(mod, method, "link" + letter, mask)


def closure(roots, text):
    todo, included, outside = list(roots), set(), set()
    while todo:
        f = todo.pop()
        if f in included:
            continue
        included.add(f)
        for name in re.findall(r"^import ([\w.]+)$", text[f], re.M):
            dep = TEST + "Queue.lean" if name == "Queue" else name.replace(".", "/") + ".lean"
            if dep.startswith(CLOSURE) or dep == TEST + "Queue.lean":
                todo.append(dep)
            else:
                outside.add(name)
    return included, outside


def pair(a, b, cost):
    return {"first": cost(a), "thenSecond": cost(b-a), "second": cost(b), "thenFirst": cost(a-b),
            "overlap": cost(a & b), "union": cost(a | b)}


def direct(family, splits, words, text, book, meter, price):
    data, ranges = partition(family, splits, words)
    anchor(data, family, text)
    cost = lambda keys: price["price"](data, keys)
    stats = lambda keys: {k: v for k, v in cost(keys).items() if k in ("total", "mechanical", "authored")}
    scopes, detail, entries = {}, {}, []
    for arm in CASES[family]:
        selected = scopes[arm] = {k for k, (_, ids, _, _) in data.items() if arm in ids}
        parts = {}
        for k in selected:
            parts.setdefault(data[k][2], set()).add(k)
        require(set(SITES[family]) - {"registration"} <= parts.keys(), "missing method")

        def join(*sites):
            return set().union(*(parts.get(site, set()) for site in sites))

        base = selected - join(*CALL)
        init = join("setup", "description", "laws", "overrides", "registration",
                    "construct" if family == "Queue" else "empty", "adopt", "move")
        common = init | join("shared")
        if family == "Queue":
            mut, obs = join("push", "full", "bothWrites"), join("size")
            recovery = join("full", "empty")
        else:
            mut, obs = join("assign", "assignment"), join("get")
            recovery = join("reset", "self", "catchB") if arm != "h" else None
        orders = None
        if arm != "h":
            require(CALL - ({"catchB"} if family == "Queue" else set()) <= parts.keys(), "missing client")
            a = base | join("callers", "callerA", "linkA")
            b = base | join("callers", "callerB", "linkB", "catchB")
            require(a | b == selected, "unpriced caller")
            orders = pair(a, b, stats)
        detail[ROUTES[arm]] = dict(provider=stats(base), setupAndInit=stats(init),
            mutatorObserver=pair(common | mut, common | obs, stats),
            boundaryOrRecovery=stats(recovery) if recovery else None,
            sites={s: stats(v) for s, v in sorted(parts.items())}, callersAB=orders, total=cost(selected))
        entries.append(dict(id=arm, family=family, capability="view", corpus="comparison", kind="provider",
            cost=[dict(path=f, lines=[lo, hi], category=price["CORE"][cat]) for f, lo, hi, cat in ranges
                  if (f, lo) in selected and cat in price["CORE"]]))
    billed = meter["effort"](dict(tasks=entries, shared=[], files=book, baseline="direct source"), ROOT)
    union = set.union(*scopes.values())
    for key, keys in {**scopes, "all": union}.items():
        expected = {price["CORE"].get(k, k): v for k, v in cost(keys).items()
                    if k in price["CORE"] or k in ("authored", "mechanical")}
        require((billed["combined"] if key == "all" else billed["tasks"][key]) == expected, "lexical union")
    extra = set(data) - union
    return dict(routes=detail, bundleGenerated=pair(scopes["b"], scopes["g"], stats),
                extra={s: stats({k for k in extra if data[k][2] == s})
                       for s in sorted({data[k][2] for k in extra})}, union=stats(union),
                wholeDirect=stats(data)), scopes


def all_lines(words, paths):
    return {(f, i) for f in paths for i in range(1, len(words[f]) + 1)}


def lexical(words, keys):
    return dict(lines=len(keys), tokens=sum(words[f][i-1] for f, i in keys))


def support(family, scopes, words, text, book):
    """Module sensitivity. Traverse imports only inside the documented boundary."""
    paths, outside, detail, selections = set(), set(), {}, {}
    for arm in CASES[family]:
        if arm == "h":
            continue
        root = path(family, dict(b="Link", w="@Queue", g="@QueueDescription"
                                if family == "Queue" else "@Unique")[arm])
        files, missing = closure([root], text)
        paths |= files
        outside |= missing
        native = {f for f in files if "-- Generated by theseus import" in text[f].splitlines()[:4]}
        require(len(native) == 3, "native translations")
        check = set()
        for f in sorted(native):
            stamps = re.findall(r"^-- (examples/library/\S+) SHA256 (\w+)$", text[f], re.M)
            require(stamps and all(book[name] == pin for name, pin in stamps), "native hash")
            check.update(k for k, _ in stamps)
        require(check == {f"examples/library/{family.lower()}_{i}.cpp" for i in "ab"} |
                {"examples/library/" + ("queue.hpp" if family == "Queue" else "unique_int.hpp")}, "clients")
        paths |= check
        files -= native
        active = scopes[arm]
        selected = {f for f, _ in active}
        require(selected <= files, "unimported direct module")
        whole = all_lines(words, files)
        selections[arm] = whole
        cost = lambda paths: lexical(words, all_lines(words, paths))
        detail[ROUTES[arm]] = dict(unallocated=cost(files - selected),
            remainingDirect=lexical(words, all_lines(words, selected) - active), whole=cost(files),
            native=cost(native), cpp=cost(check), files=sorted(files))
    return dict(routes=detail, omittedImports=sorted(outside)), paths, selections


# The method experiment varies a different choice. Never substitute Unique B/C
# for the A/B pair, even where one answer agrees.
def matching(family, words, text):
    q = family == "Queue"
    mod, support = (path(family, "@" + prefix + family) for prefix in ("Match", "Refine"))
    span = lambda f, a, b: {(f, i) for i in range(a, b+1)}
    take = lambda a, b: span(mod, a, b)
    extra = lambda a, b: span(support, a, b)
    if q:
        common = take(1, 25) | take(36, 120) | take(125, 139) | take(212, 212)
        picks, link = [take(26, 31), take(32, 35)], 155
        a, b = take(140, 140) | take(143, 148), take(141, 142) | take(149, 154)
        methods = [take(i, i) for i in range(121, 125)]
        adapter = extra(1, 73) | extra(148, 148)
    else:
        common = take(1, 60) | take(74, 99) | take(106, 126) | take(214, 214)
        picks, link = [take(61, 68), take(69, 73)], 143
        a = take(127, 130) | take(135, 136)
        b = take(131, 134) | take(137, 142)
        methods = [take(100, 100), take(101, 101), take(102, 103), take(104, 105)]
        adapter = extra(1, 15) | extra(108, 182) | extra(216, 216)
    cost = lambda keys: lexical(words, keys)
    totals, union = {}, set()
    for idx, arm in enumerate(("direct", "matcher", "adapter", "both")):
        j = link + 2*idx
        for i, suffix in enumerate("AB" if q else "BC"):
            require(text[mod].splitlines()[j+i-1].startswith(f"theorem {arm}{suffix} : "), "matching link")
        base = common | picks[idx % 2] | methods[idx] | (adapter if idx >= 2 else set())
        left, right = base | a | take(j, j), base | b | take(j+1, j+1)
        totals[arm] = dict(base=cost(base), callers=pair(left, right, cost))
        union |= left | right
    return dict(pair="AB" if q else "BC", totals=totals, union=cost(union)), {mod, support}


# Only the direct body and Get adapter, after locator and representation setup.
OBSERVER = {"A": ("AccumulatorMethods", [(38, 42), (60, 79)]),
            "C": ("EqualProvider", [(78, 83), (140, 158)]),
            "D": ("AlternativeProvider", [(47, 52), (136, 143), (248, 272)])}


def accumulator(words, text, price):
    # Read the existing literal assignments without invoking the other reader.
    tree = ast.parse(checked(SUB + "charges.py"))
    block, = [ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
              and n.targets[0].id == "BLOCKS"]
    selected, data, files = {p: set() for p in OBSERVER}, {}, {}
    for module, rows in block.items():
        f, = [k for k in words if k.endswith("/" + module + ".lean")]
        files[module] = f
        lo = 1
        for item in rows.split():
            end, mask, cat, role = item.split(":")
            for i in range(lo, int(end)+1):
                data[f, i] = CATS[cat], mask, role, words[f][i-1]
                for p in selected:
                    if mask.startswith("*") or p in mask:
                        selected[p].add((f, i))
            lo = int(end)+1
        require(lo == len(words[f])+1, "substitution partition")
    cost = lambda keys: {k: v for k, v in price["price"](data, keys).items()
                         if k in ("mechanical", "authored", "total")}
    reports = {}
    for p, (module, ranges) in OBSERVER.items():
        f = files[module]
        idx = {(f, n) for a, b in ranges for n in range(a, b+1)}
        require(idx <= selected[p] and "theorem getRule " in text[f].splitlines()[ranges[-1][0]-1],
                "observer selection")
        link = {"A": "AccumulatorLink", "C": "EqualLink", "D": "AccumulatorAlternativeLink"}[p]
        fees = [int(x) for x in re.findall(r"\.plan (\d+) :=", text[files[link]])]
        require(fees == ([5, 5] if p == "D" else [4, 4]), "constructor allowance")
        reports[p] = dict(observer=cost(idx), bothClients=cost(selected[p]), constructor=fees[0])
    return dict(providers=reports, changes={p: pair(selected["A"], selected[p], cost) for p in "CD"}), set(files.values())


def report():
    book, meter, price = load()
    text = {p: checked(p).decode() for p in book if p.endswith((".lean", ".cpp", ".hpp"))}
    words = {p: [len(meter["WORD"].findall(line)) for line in
                 meter["strip_comments"](s, Path(p).suffix).split("\n")[:len(s.splitlines())]]
             for p, s in text.items()}
    used = set(TRUST) | {PLAN}
    subs = {f for line in checked(SUB + "inputs.sha256").decode().splitlines()
            for pin, f in [line.split("  ")] if book.get(f) == pin}
    out = dict(schema="theseus.view-cost/1", acceptance=False, fullCost=None, families={})
    scopes, all_direct = {}, set()
    for family, splits in json.loads(checked(MAP)).items():
        bill, groups = direct(family, splits, words, text, book, meter, price)
        bill["modules"], paths, scopes[family] = support(family, groups, words, text, book)
        bill["matching"], match = matching(family, words, text)
        out["families"][family] = bill
        used |= paths | match
        all_direct |= set.union(*groups.values())
    out["accumulator"], changed = accumulator(words, text, price)
    require(changed <= subs, "substitution pins")
    used |= changed
    out["wholeOrdersQueueUnique"] = {ROUTES[k]: pair(scopes["Queue"][k], scopes["Unique"][k],
        lambda keys: lexical(words, keys)) for k in "bg"}
    out["directUnion"] = lexical(words, all_direct)
    out["supplements"] = {}
    for group, paths in SUPPLEMENTS.items():
        require(used.isdisjoint(paths), "supplement overlap")
        out["supplements"][group] = lexical(words, all_lines(words, paths))
        used.update(paths)
    out["files"] = {p: dict(lines=len(lines), tokens=sum(lines)) for p, lines in words.items()}
    require(used == book.keys(), "unreviewed inventory " + repr(used ^ book.keys()))
    return out


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
