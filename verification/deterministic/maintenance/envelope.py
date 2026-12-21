"""Exact records for the closed A/B maintenance exercise. No cache paths or code are evaluated."""
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "pair"))
from edits import EDITS, pair

ROOT = pair.ROOT
TEST = ROOT / "tests/framework"
LIMIT = 32 * 1024 * 1024
VERSION = "theseus-edits-1"
UNITS = ("A", "B", "AB", "BA", "EditA", "EditB")
EDIT_MODULES = ("Compare", "Count", "Reset", "Replace", "ReuseCount", "ReuseReset",
                "Observers", "Rejection")
RECEIPT_MODULES = ("ReceiptProfiles", "ReceiptExport", "ReceiptCount", "ReceiptReset",
                   "ReceiptControls", "ReceiptAudit")
LOCAL = ("MaintenanceClient", "MaintenanceLink", "MaintenanceTrace")
PLANS = {"A": "count.json", "B": "reset.json"}
require = pair.require


def encode(value):
    return (json.dumps(value, ensure_ascii=False, allow_nan=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def literal(path):
    require(path.is_file() and not path.is_symlink(), "expected a regular data file")
    with path.open("rb") as stream:
        data = stream.read(LIMIT + 1)
    require(len(data) <= LIMIT, "oversized envelope")
    obj = json.loads(data.decode("utf-8"))
    require(type(obj) is dict and obj.get("version") == VERSION and encode(obj) == data,
            "unknown version, duplicate keys or noncanonical data")
    return obj


def text(path):
    return path.read_bytes().decode("utf-8")


def closure(unit, folder):
    """Record even earlier unsuccessful quoted-include probes in native search order."""
    expected = unit.sources()
    files, probes = {}, []
    roots = [pair.SRC / d for d in unit.roots]

    def visit(path):
        label = str(path)
        require(label in expected and label not in files, f"unexpected include {label}")
        src = folder / path
        require(src.resolve() == src and src.is_file(), f"unexpected source {src}")
        files[label] = text(src)
        for line in files[label].splitlines():
            if not line.lstrip().startswith("#") or line == "#pragma once":
                continue
            directive = re.fullmatch(r'#include "(\w+\.hpp)"', line)
            require(directive, "unsupported include directive")
            for d in dict.fromkeys([path.parent, *roots]):
                rel = d / directive[1]
                source = folder / rel
                require(not source.is_symlink(), f"symlink in include search {rel}")
                found = source.is_file()
                probes.append([label, str(rel), found])
                if found:
                    visit(rel)
                    break
            else:
                raise ValueError(f"unresolved include in {label}")
    visit(Path(expected[0]))
    require(list(files) == expected, f"include order mismatch for {unit.stem}")
    return dict(files=files, order=expected, roots=list(map(str, roots)), probes=probes)


def bundles(ref, edits):
    result = {}
    for name in UNITS:
        stem = name.removeprefix("Edit")
        unit = pair.UNITS[stem]
        changed = stem != name
        src = edits / name if changed else ROOT
        record = closure(unit, src)
        if changed:
            file, old, new = EDITS[stem]
            expected = dict(result[stem]["files"])
            label = str(pair.SRC / file)
            require(expected[label].count(old.decode()) == 1, "ambiguous baseline edit")
            expected[label] = expected[label].replace(old.decode(), new.decode())
            require(record["files"] == expected, f"{name} is not the fixed edit")
        generated = pair.translation(edits if changed else ref, name)
        require(generated.resolve() == generated, "indirect generated module")
        program = "Pair.edit" + stem if changed else unit.name
        code = text(generated)
        flags = re.findall(r"^-- Flags (.+)$", code, re.M)
        require(len(flags) == 1 and f"def {program}_declarations :" in code and
                f"def {program} : Theseus.Program :=" in code, "unexpected import")
        result[name] = dict(**record, module=name, program=program, code=code, flags=flags[0])
    return result


def source(module):
    if module in UNITS:
        return None  # Native-generated text already in the corresponding bundle.
    top = module.split(".")[0]
    if top in {"Lean", "Init", "Std", "Batteries", "Iris", "Qq"}:
        return None
    if top in {"Theseus", "tests"}:
        return ROOT / Path(*module.split(".")).with_suffix(".lean")
    folder = ("edits" if module in EDIT_MODULES else "receipts" if module in RECEIPT_MODULES
              else "maintenance" if module in LOCAL else "")
    require(folder or module in {"AccumulatorPublic", "Accumulator", "OwnerDestroy", "Shift"},
            f"uncovered imported module {module}")
    return TEST / folder / (module + ".lean")


def dependencies(graph, search):
    """Pin exact project source and all ordered import edges. IDs are prefilters only."""
    paths = {ROOT / s for s in ("lakefile.toml", "lean-toolchain", "lake-manifest.json",
             "verification/deterministic/matrix/plan.json", "Theseus/Frontend/Import.lean",
             "Theseus/Frontend/Clang.lean", "Main.lean")}
    paths.update((ROOT / "Theseus/Frontend").rglob("*.lean"))
    paths.update([HERE / "envelope.py", HERE / "maintain.py", source("MaintenanceTrace"),
                  HERE.parent / "pair/generate.py", HERE.parent / "pair/edits.py"])
    modules = {}
    for mod, imports in graph["modules"]:
        name = Path(*mod.split(".")).with_suffix(".olean")
        # The first root containing a top-level package owns its descendants.
        package = mod.split(".")[0]
        index = next((i for i, root in enumerate(search) if
                      (root / package).is_dir() or (root / (package + ".olean")).is_file()), None)
        require(index is not None and mod not in modules, f"unresolved or duplicate {mod}")
        obj = search[index] / name
        require(obj.is_file(), f"shadowed module {mod}")
        src = source(mod)
        if src:
            paths.add(src)
        entry = {"imports": imports, "root": index, "absentBefore": list(range(index))}
        if index != 0:
            entry["objectId"] = pair.digest(obj)
        else:
            require(mod in (*UNITS, "Compare", *RECEIPT_MODULES, *LOCAL), "foreign local object")
            entry["fresh"] = True
        modules[mod] = entry
    require(all(name in modules and modules[name]["root"] == 0
                for name in (*UNITS, "Compare", *RECEIPT_MODULES, *LOCAL[:-1])),
            "a stale local object won import resolution")
    require(len(graph["terms"]) == len({t[0] for t in graph["terms"]}),
            "ambiguous term spelling")
    return dict(modules=modules, terms={n: [mod, uses] for n, mod, uses in graph["terms"]},
                targets={r["name"]: [r["type"], sorted(r["axioms"])] for r in graph["roots"]},
                sources={str(p.relative_to(ROOT)): text(p) for p in sorted(paths)})


def compare_programs(programs, native, side):
    before, after = programs[side], programs["Edit" + side]
    changed = [i for i, (x, y) in enumerate(zip(before["definitions"], after["definitions"],
                                                 strict=True)) if x != y]
    require(changed == ([9, 10, 11, 12] if side == "A" else [4]), "different changed bodies")
    for read in ("observer", "retained", "negative", "order", "policy"):
        require(before[read] == after[read], f"{side} changed {read}")
    require(not after["negative"]["matches"] and not after["negative"]["constant"],
            "lost negative lookup")
    require(before["changed"]["matches"] == after["changed"]["matches"] == 1 and
            before["changed"]["body"] and after["changed"]["body"] and
            before["changed"]["body"] != after["changed"]["body"], "stale selected body")
    file, old, new = EDITS[side]
    label = str(pair.SRC / file)
    lines = native[side]["files"][label].split(old.decode())[0].count("\n") + 1
    return dict(subject=side, source=label, firstLine=lines,
                span={"before": old.decode(), "after": new.decode()},
                declaration={"changed": changed, "observer": 2, "disposition": "recheck"},
                effect={"keepAsCandidate": ["observer", "retained"],
                        "reprove": after["changed"]["path"],
                        "selection": after["changed"]["signature"],
                        "retainedSlots": 0 if side == "A" else 7,
                        "siblingSlots": [0, 0] if side == "A" else [2, 3]})


def changes(old, new, path=()):
    """Complete canonical comparison, including ordered lists and type changes."""
    if old is new:
        return
    if type(old) is dict and type(new) is dict:
        for key in sorted(old.keys() | new.keys()):
            if key in old and key in new:
                yield from changes(old[key], new[key], (*path, key))
            else:
                yield ["added" if key in new else "removed", [*path, key]]
    elif encode(old) != encode(new):
        yield ["changed", list(path)]

def validate(prior, expected, event, *, partial=False):
    """A candidate can be rejected before compilation. Only a final full check can succeed."""
    if prior is None:
        return
    old = ({k: prior[k] for k in expected if k in prior} if partial else prior)
    if encode(old) == encode(expected):
        return
    for action, path in changes(old, expected):
        event("difference", action=action, path=path)
    event("invalidate", scope="both", reason="dependency mismatch",
          obsolete=2, revalidated=0, widened=True)
    raise ValueError("stale envelope, rerun without --candidate")


def trusted_inputs(proofs, reuse):
    """Prefilter the public development prerequisites using only paths selected by this tool."""
    def check(release, manifests, items):
        lines = set()
        for file in manifests:
            lines.update(text(release / file).splitlines())
        for path in items:
            require(f"{pair.digest(path)}  {path}" in lines, f"rebuild prerequisite {path}")

    def files(directory, names):
        for name in names:
            yield source(name).relative_to(ROOT)
            yield directory / "objects" / (name + ".olean")

    check(proofs, ("consumers.sha256", "objects.sha256"), files(proofs, [
        "Accumulator", "AccumulatorPublic", "OwnerDestroy", "Shift"]))
    check(reuse, ("checked.sha256",), files(reuse, EDIT_MODULES[1:]))
