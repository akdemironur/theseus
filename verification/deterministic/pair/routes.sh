#!/usr/bin/env bash
# From the project root. Pass a verified Both output, or the generated
# pair directory with LEAN_PATH from the last provider step in combined.md.
# --plan checks prerequisites without invoking Lake or writing any files.
set -euo pipefail
plan=0
if [[ ${1:-} == --plan ]]; then plan=1; shift; fi
if [[ $# != 2 || $1 != /* || $2 != /* || $2 == *:* || -L $2 ]]; then
  echo 'usage: bash verification/deterministic/pair/routes.sh [--plan] /absolute/inputs /absolute/new-output' >&2
  exit 2
fi
base=$(realpath -e "$1")
out=$(realpath -m "$2")
src=tests/framework/shift
modules=(DirectA DirectB PrefixBinding Stable StableControls GeneralA GeneralB
  ShiftClients ShiftRoutes ShiftResults ShiftAudit)
if [[ -f $base/verified.json ]]; then
  LEAN_PATH="$base/proofs:$base/witness:$base/native"
else
  : "${LEAN_PATH:?set the Combined provider search path}"
fi
export LEAN_NUM_THREADS=1 LEAN_PATH="$out/objects:$LEAN_PATH"
unset LEAN_SRC_PATH

function route_inputs {
  python3 -I -B - "$base" "$out" "$1" "${modules[@]}" <<'PY'
from contextlib import redirect_stdout
from pathlib import Path
import json, os, sys

root = Path.cwd()
d = Path("verification/deterministic")
sys.path[:0] = [str(d / name) for name in ("development", "package-audit", "pair")]
import catalog as c
import check as audit
import generate as pair
from framework_replay import require, digest

base, out = map(Path, sys.argv[1:3])
search, names = sys.argv[3], sys.argv[4:]
src = Path("tests/framework/shift")
require(root == c.ROOT and not out.is_relative_to(root) and not out.is_relative_to(base), "external output required")
if not search:
    require(not out.exists() or (out.is_dir() and not any(out.iterdir())), "output already populated")
require(set(names) == {f.stem for f in src.glob("*.lean")} and len(names) == 11, "shift module inventory")
prefix = audit.default_prefix()
lake = audit.search_roots(prefix)
paths = os.environ["LEAN_PATH"].split(":")
app = [audit.canonical(p) for p in paths[1:]]
require(all(Path(p).is_absolute() for p in paths) and len(set(app)) == len(app), "invalid input roots")
roots = [*lake, out / "objects", *app]
if search:
    require(search.split(":") == list(map(str, roots)), "unexpected Lake search order")
plans = [audit.recipe(name) for name in audit.GROUPS["Both"]]
sources = {m: Path(f) for plan in plans for _, m, f in audit.units(plan)}
pins = {d / f for f in ("pair/routes.sh", "pair/generate.py", "package-audit/check.py", "development/catalog.py")}
pins.update(map(Path, ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "scripts/framework_replay.py"]))
pins.update(prefix / "bin" / tool for tool in ("lean", "lake", "leanchecker"))
pins.update(d / "packages" / (p["name"] + ".json") for p in plans)
if (base / "verified.json").exists():
    files = {f: root / f for plan in plans for f in audit.sources(plan)}
    expected = audit.expectations("Both")
    audit.check_output(base, prefix, plans, files, audit.declarations(files, plans), expected, False)
    native = base / "native"
    pins.update([base / "inputs.json", base / "verified.json"])
else:
    with redirect_stdout(sys.stderr):
        pair.check(base)
    native = base / "lean"
    pins.add(base / "manifest.json")
    require(base / "oleans" in app, "missing generated object directory")
    for name in [*pair.UNITS, "PairBindings"]:
        hits = [r / c.obj(name) for r in roots if (r / c.obj(name)).exists()]
        require(hits and hits[0] == base / "oleans" / c.obj(name) and len({digest(p) for p in hits}) == 1,
                "shadowed native input " + name)
sources.update({m: native / (m + ".lean") for m in pair.UNITS})
sources.update({m: src / (m + ".lean") for m in names})
seen, graph = set(), {}
for name in names:
    require(not any((r / c.obj(name)).exists() for r in lake + app), "stale route object " + name)

def visit(name):
    top = name.split(".")[0]
    if name in seen or top in c.EXTERNAL:
        return
    seen.add(name)
    f = sources[name] if name in sources else Path(c.source(name)[1])
    pins.add(f)
    if name not in names:
        # Lean selects the first search root owning a dotted namespace.
        hits = [r / c.obj(name) for r in lake + app
                if (r / top).is_dir() or (r / (top + ".olean")).exists()]
        require(hits and hits[0].is_file(), "unresolved or shadowed import " + name)
        same = {digest(p) for p in hits if p.is_file()}
        require(len(same) == 1, "ambiguous prerequisite " + name)
        pins.add(hits[0])
    graph[name] = c.imports(name, str(f))
    for dep in graph[name]:
        visit(dep)

for name in names:
    visit(name)
    require(all(dep not in names or names.index(dep) < names.index(name) for dep in graph[name]),
            "non-topological import in " + name)
def closure(module):
    reached, pending = set(), [module]
    while pending:
        name = pending.pop()
        if name in graph and name not in reached:
            reached.add(name)
            pending.extend(graph[name])
    return reached

require(closure("ShiftAudit") == set(graph), "audit must import every shift module")
require("Theseus.Framework.TransportBody" not in closure("Stable"), "shadowed stable proof")
require("Theseus.Framework.TransportBody" in closure("ShiftClients"), "missing other proof origin")
require("OwnerSingle" in closure("ShiftRoutes"), "pre-split owner inputs")
require(not closure("ShiftRoutes") & {"CombinedWitness", "CombinedRealization", "CombinedResults"},
        "comparison imports prior conclusions or execution")
require("CombinedWitness" in closure("ShiftResults"), "missing witness module")
print(json.dumps(dict(order=names, search=list(map(str, roots)), graph=graph,
                     pins={str(p): digest(p) for p in sorted(pins)}), indent=2, sort_keys=True))
PY
}

if ((plan)); then route_inputs ""; exit; fi
inputs=$(route_inputs "")
mkdir -p "$out"
mkdir "$out/objects" "$out/logs"
printf '%s\n' "$inputs" >"$out/inputs.json"
lake env printenv LEAN_PATH > "$out/search"
route_inputs "$(cat "$out/search")" | cmp "$out/inputs.json" -

function run_route {
  local id=$1 status=0
  shift
  printf '%q ' "$@" >"$out/logs/$id.cmd"
  /usr/bin/time -v -o "$out/logs/$id.time" "$@" >"$out/logs/$id.log" 2>&1 || status=$?
  echo "$status" >"$out/logs/$id.status"
  if ((status)); then tail -30 "$out/logs/$id.log" >&2; return "$status"; fi
}
for mod in "${modules[@]}"; do
  obj="$out/objects/$mod.olean"
  run_route "$mod" lake env lean -j1 -R "$src" -o "$obj" "$src/$mod.lean"
  sha256sum "$obj" >>"$out/objects.sha256"
done
python3 -I -B - "$out" <<'PY'
from pathlib import Path
import re, sys
sys.path.insert(0, "verification/deterministic/package-audit")
import check as a

out = Path(sys.argv[1])
inputs = a.read(out / "inputs.json")
modules = inputs["order"]
a.exact(out / "objects", [m + ".olean" for m in modules])
counts = [14,16,3,10,6,12,12,3,17,11,0]
with (out / "axioms").open("x") as log:
    for m, count in zip(modules, counts, strict=True):
        text = (Path("tests/framework/shift") / (m + ".lean")).read_text()
        lines = (out / "logs" / (m + ".log")).read_text()
        result = a.audit_text(m, text, lines, set(inputs["graph"]))
        ns = "Pair.Stable" if m.startswith("Stable") else m
        names = [ns + "." + n for n in re.findall(r"^#print axioms (\S+)", text, re.M)]
        a.need(len(set(names)) == len(names) == count, "unexpected report count " + m)
        a.same([n for n, _ in result["axioms"]], names, "named reports " + m)
        if m == "ShiftAudit":
            expected = ["proof occurrence Theseus.Framework.Transport." + suffix +
                        " in Stable also resolves in Theseus.Framework.TransportBody"
                        for suffix in ("Shift.action.eq_1", "Action.mk.congr_simp")]
            a.same(lines.splitlines(), expected, "duplicate proof occurrences")
        else:
            a.need(not result["duplicateOccurrences"], "unexpected output " + m)
            log.write(lines)
PY
run_route kernel lake env leanchecker -v "${modules[@]}"
printf 'replaying %s\n' "${modules[@]}" | LC_ALL=C sort > "$out/expected"
LC_ALL=C sort "$out/logs/kernel.log" | cmp "$out/expected" -
sha256sum --quiet -c "$out/objects.sha256"
route_inputs "$(lake env printenv LEAN_PATH)" | cmp "$out/inputs.json" -
wc -l "$out/axioms" "$out/logs/kernel.log"
