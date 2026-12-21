"""Bounded lexical comparison of two Phase 5 development sites. No Lean execution."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
METER = "scripts/framework_measure.py"
PLAN = "verification/deterministic/matrix/plan.json"
SITE = "tests/framework/synthesis"
ENGINE = "Theseus/Framework"
ENGINES = ("Recurrence Invariant InvariantProof InvariantReplay Propagation PropagationProof "
           "Auxiliary AuxiliaryMode").split()
BASE = "JointLoop Occurrence WhileVC SelectionMode Segments".split()
METHODS = "deletion branch widening conjunction constrained".split()
# End line inclusive. Each new block starts immediately after the previous one.
# H = goal statement, P = following proof text. W includes call and publication.
BLOCKS = {
    "RecurrenceCases": "48:sites 55:seriesFormula 62:checksumFormula 79:seriesSafe 93:checksumSafe "
                       "103:checksumStep 110:seriesStep 111:end",
    "RecurrenceSeries": "9:setup 63:physical 72:model 82:plan 87:H 128:P 132:end",
    "RecurrenceChecksum": "10:setup 43:model 83:balance 112:physical 122:controls",
    "RecurrenceLoop": "11:setup 20:plan 22:model 27:H 80:P 85:suffix 106:publish 109:end",
    "RecurrenceSeriesCall": "39:setup 73:W 79:goal 91:lift 95:end",
    "RecurrenceCall": "64:setup 87:W 100:post 105:goal 119:lift 131:framed",
    "InvariantCases": "15:origins 25:scalarSafe 38:listSafe 51:infer 57:limited 62:picks 65:end",
    "InvariantSeries": "12:setup 21:plan 44:laws 49:H 86:P 123:W 129:goal 141:lift 145:end",
    "InvariantList": "14:setup 20:plan 55:laws 60:H 106:P 151:W 156:goal 170:lift 174:end",
    "PropagationCases": "60:profiles 70:check 95:controls",
    "PropagationSeries": "12:setup 22:plan 60:laws 65:H 96:P 99:end",
    "PropagationChecksum": "13:setup 30:plan 77:laws 83:H 136:P 139:end",
    "TemplateFacts": "18:interface 28:direct 34:inferred 38:same 45:stop 66:controls",
    "TemplateSeries": "12:setup 22:plan 59:laws 64:H 95:P 132:W 141:goal 154:lift "
                      "157:end 158:direct 159:inferred 163:prints",
    "TemplateChecksum": "12:setup 29:plan 76:laws 82:H 135:P 178:W 186:goal 201:lift "
                        "204:end 205:direct 206:inferred 210:prints",
    "AuxiliaryCases": "15:context 18:lookup 20:H 22:P 25:end",
    "AuxiliaryControls": "11:setup 19:explicit 21:H 22:P 98:controls",
    "AuxiliaryChecksum": "14:setup 18:replay 63:laws 71:sharedChild 94:restore 102:H 104:P 108:end",
    "RecurrenceControls": "7:setup 19:series 32:checksum 105:controls",
    "InvariantControls": "31:before 37:physical 145:after",
    "Recurrence.hpp": "3:setup 12:series 28:checksum",
}
OTHERS = ("RecurrenceActivation RecurrenceFrame RecurrencePhysical RecurrenceAudit "
          "InvariantAudit PropagationAudit PropagationControls AuxiliaryReverse AuxiliaryAudit").split()
PATHS = {m: f"{SITE}/{m}.lean" for m in [*BLOCKS, *OTHERS] if m != "Recurrence.hpp"}
PATHS.update({m: f"{ENGINE}/{m}.lean" for m in ENGINES + BASE})
PATHS.update({"Recurrence.hpp": f"{SITE}/Recurrence.hpp", "int_list.hpp": "examples/library/int_list.hpp"})
LOOPS = {
    "series": ("RecurrenceSeries", "RecurrenceSeriesCall", "InvariantSeries", "PropagationSeries", "TemplateSeries"),
    "checksum": ("RecurrenceLoop", "RecurrenceCall", "InvariantList", "PropagationChecksum", "TemplateChecksum"),
}


def check(ok, why):
    if not ok:
        raise ValueError(why)


def read_pins(path):
    pins = {}
    for line in path.read_text().splitlines():
        digest, name = line.split("  ", 1)
        check(name not in pins and re.fullmatch("[0-9a-f]{64}", digest), "invalid pin " + name)
        pins[name] = digest
    return pins


def load():
    pins = read_pins(HERE / "inputs.sha256")
    check(set(pins) == {PLAN, METER, *PATHS.values()}, "input inventory")
    check(pins[METER] == "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
          "lexical policy")
    for name, digest in pins.items():
        p = ROOT / name
        check(p.resolve(strict=True) == p and sha256(p.read_bytes()).hexdigest() == digest, "stale " + name)
    matrix = [r for r in json.loads((ROOT / PLAN).read_text())["rows"] if r["phase"] == 5]
    check([r["id"] for r in matrix] == ["infer", "candidate", "recurrence", "lemma"], "matrix")
    check(matrix[1]["arms"] == [m if m != "branch" else "branch-interval-affine" for m in METHODS], "arms")
    meter = runpy.run_path(str(ROOT / METER))
    clean = {}
    for mod, rel in PATHS.items():
        text = (ROOT / rel).read_text()
        lines = meter["strip_comments"](text, Path(rel).suffix).split("\n")
        clean[mod] = lines[:len(text.splitlines())]
    return pins, meter, clean


def partition(clean):
    groups = {}
    for mod, lines in clean.items():
        start = 0
        for part in BLOCKS.get(mod, f"{len(lines)}:whole").split():
            end, role = part.split(":")
            key = mod + "." + role
            check(start < int(end) <= len(lines) and key not in groups, "bad interval " + key)
            groups[key] = {(mod, i) for i in range(start, int(end))}
            start = int(end)
        check(start == len(lines), "unpriced tail " + mod)
    return groups


def signatures(clean, groups):
    def text(mod, role):
        return " ".join(" ".join(clean[m][i] for m, i in sorted(groups[mod + "." + role])).split())

    def head(mod, name):
        h = text(mod, "H")
        check(h.startswith("theorem " + name + " ") and h.endswith(" := by"), "root " + mod)
        return h[len("theorem " + name + " "):-6]

    check("  | " + " | ".join(METHODS) in clean["Propagation"], "method constructors")
    out = {}
    for case, (rec, call, inv, prop, tmpl) in LOOPS.items():
        traversal = head(rec, "traverse").removeprefix("{k : Code} {vs : Stack} ")
        for m, binder in [(inv, ""), (prop, "(arm : Method) " if case == "series" else "(arm : Propagation.Method) "),
                          (tmpl, f"(arm : Facts .{case}) ")]:
            actual = head(m, "traverse").replace("RecurrenceChecksum.start all", "start all")
            check(actual == binder + traversal, "traversal " + m)
        invocation = text(call, "goal")
        check(text(inv, "goal") == invocation, "invocation " + inv)
        params = "{n : Nat}" if case == "series" else "{s : Site} {all : List Node}"
        expected = invocation.replace("theorem invocation ", "def Goal : Prop := ∀ {m : Memory} " +
                                      params + " {k : Code} {vs : Stack} ").replace(" : Invocation", ", Invocation")
        expected = expected.removesuffix(" := by") + f" theorem invocation (arm : Facts .{case}) : Goal := by"
        check(re.sub(r"\(_(runtime|nz|live|bound|room|phase) :", r"(\1 :", text(tmpl, "goal")) == expected, "goal " + tmpl)
        check(text(tmpl, "direct") == "theorem template : Goal := invocation (direct _)" and
              text(tmpl, "inferred") ==
              "theorem automatic (mode : Propagation.Method) : Goal := invocation (inferred _ mode)", "selection " + tmpl)
        out[case] = {"traversal": traversal, "invocation": invocation}
    check(head("AuxiliaryControls", "explicitParent") == head("AuxiliaryCases", "generated"), "ticket equality")
    check("cpp_aux_replay 3" in text("AuxiliaryChecksum", "replay") and
          "InvariantList.invocation" in text("AuxiliaryChecksum", "P"), "split adapter")
    out["tickets"] = head("AuxiliaryCases", "generated")
    return out


def prices(clean, meter):
    groups = partition(clean)
    words = {m: [len(meter["WORD"].findall(line)) for line in lines] for m, lines in clean.items()}

    def union(*keys):
        return set().union(*(groups[k] for k in keys))

    def price(lines):
        return {"lines": len(lines), "tokens": sum(words[m][i] for m, i in lines)}

    def parts(mod, roles):
        return union(*(mod + "." + role for role in roles.split()))

    whole = {m: {(m, i) for i in range(len(lines))} for m, lines in clean.items()}

    def files(mods):
        return set().union(*(whole[m] for m in mods))

    # Only cross import edges between selected source files. Do not count an
    # unknown import as free. Report the frontier separately for each closure.
    names = {("Theseus.Framework." if m in ENGINES + BASE else "") + m: m for m in PATHS}
    imports = {m: {s.split()[1] for s in lines if s.startswith("import ")} for m, lines in clean.items()}

    def closure(*roots):
        seen, frontier, todo = set(), set(), list(roots)
        while todo:
            mod = todo.pop()
            if mod in seen:
                continue
            seen.add(mod)
            frontier.update(imports[mod] - names.keys())
            todo.extend(names[n] for n in imports[mod] & names.keys())
        return {"modules": sorted(seen), "frontier": sorted(frontier),
                "selectedTotal": price(files(seen)),
                "examples": price(files(seen - set(ENGINES + BASE))),
                "engines": price(files(seen & set(ENGINES))),
                "otherFramework": price(files(seen & set(BASE)))}

    result = {"heads": signatures(clean, groups), "methods": METHODS, "kernelTermNodes": None,
              "files": {m: price(lines) for m, lines in whole.items()},
              "blocks": {key: price(lines) for key, lines in groups.items()},
              "closures": {}, "cuts": {}, "unions": {}}
    unions = {}
    for case, (rec, call, inv, prop, tmpl) in LOOPS.items():
        scalar = case == "series"
        core = parts("RecurrenceCases", f"sites {case}Formula {case}Safe {case}Step")
        core |= parts(rec, "setup plan model")
        physical = parts(rec, "physical") if scalar else (
            files(["RecurrenceFrame", "RecurrencePhysical"]) | parts("RecurrenceChecksum", "physical"))
        if not scalar:
            core |= parts("RecurrenceChecksum", "setup model balance")
        entry = whole["RecurrenceActivation"] | parts(call, "setup")
        if not scalar:
            entry |= parts(call, "post") | parts(rec, "suffix")
        base = parts("InvariantCases", "origins") | parts("PropagationCases", "profiles")
        selection = base | parts("PropagationCases", "check")
        facts = parts("TemplateFacts", "interface stop")
        paths = {
            "plan": (rec, set()),
            "invariant": (inv, parts("InvariantCases", "origins scalarSafe listSafe infer picks")),
            "propagation": (prop, selection),
            "fixed": (tmpl, base | facts | parts("TemplateFacts", "direct")),
            "automatic": (tmpl, selection | facts | parts("TemplateFacts", "inferred")),
        }
        cuts = {"physicalSupport": price(physical), "common": price(core), "activation": price(entry),
                "physicalOnly": None}
        for route, (root, registration) in paths.items():
            extra = parts(root, "setup plan laws") if root != rec else set()
            traversal = core | physical | registration | extra | parts(root, "H P")
            unions.setdefault((route, "traversal"), set()).update(traversal)
            row = {"registration": price(registration), "extra": price(extra),
                   "traversal": price(traversal), "invocation": None}
            result["closures"][root] = closure(root)
            if root != prop:
                caller = call if root == rec else root
                wrap = parts(caller, "W goal lift")
                if root == rec and not scalar:
                    wrap |= parts(rec, "publish")
                if root == tmpl:
                    wrap |= parts(root, "direct" if route == "fixed" else "inferred")
                invocation = traversal | entry | wrap
                unions.setdefault((route, "invocation"), set()).update(invocation)
                row.update(wrapper=price(wrap), invocation=price(invocation))
                result["closures"][caller] = closure(caller)
            cuts[route] = row
        result["cuts"][case] = cuts
    for (route, cut), lines in unions.items():
        result["unions"][route + "." + cut] = price(lines)
    result["unions"]["allMatchedLoops"] = price(set().union(*unions.values()))
    for idx in range(5):
        roots = [mods[idx] for mods in LOOPS.values()]
        result["closures"]["+".join(roots)] = closure(*roots)
    for root in ["AuxiliaryCases", "AuxiliaryControls", "AuxiliaryChecksum", "RecurrenceControls"]:
        result["closures"][root] = closure(root)
    result["ticketEquality"] = {
        "explicit": price(parts("AuxiliaryControls", "explicit H P")),
        "generated": price(parts("AuxiliaryCases", "H P")),
        "common": price(parts("AuxiliaryCases", "context")),
        "lookupOnly": None,
    }
    result["unions"]["engines"] = price(files(ENGINES))
    result["unions"]["otherFramework"] = price(files(BASE))
    result["unions"]["examples"] = price(files([m for m in PATHS if PATHS[m].startswith(SITE + "/")
                                               and m != "Recurrence.hpp"]))
    return result


def artifacts(evidence, pins, meter):
    """Optional whole-object sizes. Read only named files, never import an object."""
    evidence = evidence.resolve(strict=True)
    sizes = {}
    for group in ("Recurrence", "Invariant", "Propagation", "Auxiliary", "Template"):
        folder = evidence / ("templates-01" if group == "Template" else group.lower() + "-01")
        if group != "Template":
            log = read_pins(folder / "final.sha256")
        for mod, source in PATHS.items():
            if not mod.startswith(group) or not source.endswith(".lean"):
                continue
            if group == "Template":
                seq = {"TemplateFacts": "01", "TemplateSeries": "03", "TemplateChecksum": "04"}[mod]
                job = folder / "logs" / (seq + "-" + mod)
                check((job / "status").read_text().strip() == "0", "unsuccessful " + mod)
                log = read_pins(job / "pins")
            obj = (".lake/build/lib/lean/" + source[:-5] + ".olean" if mod in ENGINES else
                   str(folder / "objects" / (mod + ".olean")))
            if log.get(source) != pins[source] or obj not in log:
                sizes[mod] = None
                continue
            data = (ROOT / obj).read_bytes()
            check(sha256(data).hexdigest() == log[obj], "stale object " + mod)
            sizes[mod] = {"bytes": len(data), "sha256": log[obj]}
    rec = evidence / "recurrence-01"
    path = rec / "RecurrenceSource.lean"
    data = path.read_bytes()
    digest = sha256(data).hexdigest()
    check(digest == read_pins(rec / "final.sha256")[str(path)], "generated source")
    text = data.decode()
    generated = {"lines": len(text.splitlines()), "sha256": digest,
                 "tokens": len(meter["WORD"].findall(meter["strip_comments"](text, ".lean")))}
    return {"objects": sizes, "generatedRecurrenceSource": generated}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, help="optional original development evidence root")
    args = parser.parse_args()
    pins, meter, clean = load()
    report = prices(clean, meter)
    if args.evidence:
        report.update(artifacts(args.evidence, pins, meter))
    print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
