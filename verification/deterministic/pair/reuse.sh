#!/usr/bin/env bash
# Check the fixed edit parents against the exact existing input and pair objects.
set -euo pipefail
if [[ $# != 4 || $1 != /* || $2 != /* || $3 != /* || $4 != /* || -e $4 ]]; then
  echo "usage: bash verification/deterministic/pair/reuse.sh /pair /transport /edits /new-output" >&2
  exit 2
fi
ref=$1
pair=$2
edits=$3
out=$4
export LEAN_NUM_THREADS=1
python3 -I -B verification/deterministic/pair/generate.py check "$ref"
sha256sum --quiet -c "$pair/engine.sha256" "$pair/consumers.sha256" "$pair/objects.sha256"
mkdir "$out"
mkdir "$out/objects" "$out/logs"
export LEAN_PATH="$out/objects:$pair/objects:$edits/oleans:$ref/oleans"
lake env printenv LEAN_PATH >"$out/search"
python3 -I -B - "$ref" "$pair" "$edits" "$out" <<'PY'
import hashlib, json, os, sys
from pathlib import Path

ref, pair, edits, out = map(Path, sys.argv[1:])
data = json.loads((edits / "edits.json").read_text())
if data["version"] != "theseus-fixed-edits-v1":
    raise SystemExit("unexpected edit schema")
pins = {
    ref / "manifest.json": data["reference"],
    Path("verification/deterministic/pair/edits.py"): data["driver"],
    Path("verification/deterministic/matrix/plan.json"): data["plan"],
    Path("tests/framework/edits/Compare.lean"): data["comparison"],
    edits / "oleans/Compare.olean": data["proof"],
}
for arm in ("A", "B"):
    row = data["edits"][arm]
    module = "Edit" + arm
    pins[ref / "lean" / (arm + ".lean")] = row["original"]
    pins[edits / "lean" / (module + ".lean")] = row["module"]
    pins[edits / "oleans" / (module + ".olean")] = row["olean"]
    for f, sha in row["inputs"].items():
        pins[edits / module / f] = sha
for name, sha in data["commands"].items():
    task = edits / "logs" / name
    pins[task / "command.json"] = sha
    record = json.loads((task / "command.json").read_text())
    if record["exit"] != int(name.endswith("-false-source")):
        raise SystemExit(f"bad command exit for {name}")
    for stream in ("stdout", "stderr"):
        pins[task / stream] = record[stream]
search = [Path(r) for r in (out / "search").read_text().strip().split(os.pathsep)]
for base in (pair / "objects", ref / "oleans", edits / "oleans"):
    for path in base.rglob("*.olean"):
        rel = path.relative_to(base)
        candidate = next((root / rel for root in search if (root / rel).exists()), None)
        if candidate != path:
            raise SystemExit(f"unexpected module {rel} at {candidate}")
with (out / "inputs.sha256").open("x") as stream:
    for file, sha in pins.items():
        if file.is_symlink() or hashlib.sha256(file.read_bytes()).hexdigest() != sha:
            raise SystemExit(f"changed input {file}")
        print(sha, file, sep="  ", file=stream)
PY

modules=(Count Reset Replace Observers Rejection ReuseCount ReuseReset ReuseChecks)
sha256sum Theseus/Framework/Revalidate.lean .lake/build/lib/lean/Theseus/Framework/Revalidate.olean \
  > "$out/checked.sha256"
for module in "${modules[@]}"; do
  src=tests/framework/edits/$module.lean
  obj="$out/objects/$module.olean"
  log="$out/logs/$module.log"
  sha256sum "$src" >> "$out/checked.sha256"
  /usr/bin/time -v -o "$out/logs/$module.time" lake env lean -j1 -R tests/framework/edits \
    -o "$obj" "$src" > "$log" 2>&1 || { head -20 "$log" >&2; exit 1; }
  sha256sum "$obj" >> "$out/checked.sha256"
  python3 -I -B - "$src" "$log" <<'PY'
from pathlib import Path
import re, sys
src, log = map(Path, sys.argv[1:])
names = re.findall(r"^#print axioms (\S+)$", src.read_text(), re.M)
reports = re.findall(r"^'([^']+)' (.*)$", log.read_text(), re.M)
if len(reports) != len(names) or not names:
    raise SystemExit(f"missing or extra axiom report for {src}")
for name, (decl, result) in zip(names, reports, strict=True):
    if not ("." + decl).endswith("." + name):
        raise SystemExit(f"wrong axiom report {decl} for {name}")
    if result == "does not depend on any axioms":
        continue
    found = re.fullmatch(r"depends on axioms: \[(.*)\]", result)
    if not found or set(found[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"unexpected axioms for {decl}")
PY
done
if grep -hE 'sorry|warning:|error:' "$out"/logs/*.log; then exit 1; fi
grep -hE 'depends on axioms:|does not depend on any axioms' "$out"/logs/*.log > "$out/axioms"
modules+=(Theseus.Framework.Revalidate EditA EditB Compare)
printf 'replaying %s\n' "${modules[@]}" | LC_ALL=C sort > "$out/expected"
test "$(uniq "$out/expected" | wc -l)" = "${#modules[@]}"
/usr/bin/time -v -o "$out/kernel.time" lake env leanchecker -v "${modules[@]}" \
  > "$out/kernel.log" 2>&1 || { tail -20 "$out/kernel.log" >&2; exit 1; }
LC_ALL=C sort "$out/kernel.log" | cmp "$out/expected" -
sha256sum --quiet -c "$out/inputs.sha256" "$out/checked.sha256" "$pair/objects.sha256"
wc -l "$out/axioms" "$out/kernel.log"
