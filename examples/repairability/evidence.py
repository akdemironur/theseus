"""Package a successful run, or check the offline Pages assets without invoking Lean."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import zipfile

from run import certificate, dart_source, here, repo


site = repo / "site/repair"
archive = site / "proofs.zip"
asset = site / "evidence.js"
files = ("Imported.lean", "Spec.lean", "Proof.lean")
names = ("shifts", "bit", "unchanged", "decision", "helper", "both", "fixed")
statuses = ("impossible", "minimum_information", "impossible", "impossible",
            "verified_repair", "verified_repair", "verified")
copy_fields = ("status", "theorem", "replayed", "lock", "translation", "editable",
               "inhabited", "bits", "encoder", "decoder", "requiredKeys", "actions", "table", "conflict")


def read(path):
    return json.loads(path.read_text())


def capture(work):
    lab, fixed = work / "lab", work / "fixed"
    sites = read(lab / "site-result.json")
    assert sites["complete"] and len(sites["reports"]) == 4
    reports = [read(lab / "shift-result.json"), read(lab / "bit-result.json"),
               *sites["reports"], read(fixed / "result.json")]
    paths = [lab / "shifts", lab / "bit", *(lab / "sites" / str(i) for i in range(4)),
             fixed / "verification/power"]
    entries = {file: (lab / file).read_bytes() for file in
               ("caller.cpp", "shifts.json", "cases.json", "both.json")}
    entries["fixed.cpp"] = (fixed / "caller.cpp").read_bytes()
    for file in ("LICENSE", "AUTHORS"):
        entries[file] = (repo / "examples/dart/platform" / file).read_bytes()
    for name, path, r, status in zip(names, paths, reports, statuses):
        certificate(r, status)
        record = {k: r[k] for k in copy_fields if k in r}
        record["boundary"] = r["boundary"]
        record["trust"] = {"replay": r["trust"]["replay"]}
        for file in files:
            entries[f"{name}/{file}"] = (path / file).read_bytes()
        if "candidateSource" in r:
            preview = (path / "candidate.cpp").read_bytes()
            assert preview.decode() == r["candidateSource"]
            entries[f"{name}/candidate.cpp"] = preview
        entries[f"{name}/report.json"] = json.dumps(record, indent=2, sort_keys=True).encode()
    entries["README.txt"] = (here / "README.md").read_bytes()
    entries["SHA256SUMS"] = "".join(f"{sha256(v).hexdigest()}  {k}\n"
                                   for k, v in sorted(entries.items())).encode()
    validate(entries)
    with zipfile.ZipFile(archive, "w") as z:
        for k, v in sorted(entries.items()):
            z.writestr(zipfile.ZipInfo(k), v, compress_type=zipfile.ZIP_DEFLATED)
    asset.write_text(javascript(entries))


def validate(entries):
    assert not any(b"/Users/" in b or b"/private/tmp/" in b or b"/home/" in b
                   for b in entries.values())
    assert entries["README.txt"] == (here / "README.md").read_bytes()
    assert entries["caller.cpp"].decode() == dart_source()
    assert entries["fixed.cpp"] == entries["caller.cpp"].replace(
        b"return (x & (x - 1)) == 0;", b"return ((x & (x - 1)) == 0) && (x != 0);")
    cases = json.loads(entries["cases.json"])["cases"]
    assert cases == [dict(args=[x], expected=v) for x, v in [(0, 0), (8, 1), (3, 0)]]
    assert json.loads(entries["both.json"]) == dict(cases=cases, returns=[0, 1])
    assert json.loads(entries["shifts.json"]) == dict(cases=cases[:1], returns=list(range(32)))
    for file in files[1:]:
        assert entries["fixed/" + file] == (here / file).read_bytes()
    records = [json.loads(entries[f"{k}/report.json"]) for k in names]
    # The information channel reaches a smaller subset of the same semantic model.
    assert len({(r["boundary"]["revision"], r["boundary"]["lean"]) for r in records}) == 1
    for name, r, status in zip(names, records, statuses):
        certificate(r, status)
        assert len(r["lock"]) == 64
        for file in files:
            assert entries[f"{name}/{file}"]
    shifts, bit, original, decision, helper, both, _ = records
    assert shifts["inhabited"] and decision["inhabited"]
    assert [t["calls"][0]["action"] for t in shifts["conflict"]["children"]] == [
        [n, []] for n in range(32)] == shifts["actions"]
    assert bit["bits"] == 1 and bit["editable"] == decision["editable"]
    assert not original["editable"] and both["editable"] == helper["editable"] + decision["editable"]
    assert helper["editable"] == helper["requiredKeys"] and "IsPowerOfTwo" in helper["requiredKeys"][0]
    assert b"arg0 == 8u" in entries["helper/candidate.cpp"]
    expected = "".join(f"{sha256(v).hexdigest()}  {k}\n"
                       for k, v in sorted(entries.items()) if k != "SHA256SUMS")
    assert entries["SHA256SUMS"] == expected.encode()
    return records


def javascript(entries):
    records = validate(entries)
    evidence = {"checks": [], "inputs": [], "shifts": [a[0] for a in records[0]["actions"]]}
    for name, r in zip(names, records):
        spec = entries[name + "/Spec.lean"].decode()
        item = dict(name=name, status=r["status"], lock=r["lock"],
                    claim="def Claim" + spec.split("def Claim", 1)[1].split("end App")[0].rstrip())
        if name in ("helper", "both"):
            item["preview"] = entries[name + "/candidate.cpp"].decode()
        evidence["checks"].append(item)
    bit = records[1]
    for case in json.loads(entries["cases.json"])["cases"]:
        (key, _), tag = next(t for t in bit["encoder"] if t[0][1] == case["args"])
        output = next(y for (k, b), y in bit["decoder"] if k == key and tag == b)
        assert output == case["expected"]
        evidence["inputs"].append(dict(x=case["args"][0], original=key[1][0], tag=tag, expected=output))
    return "// Generated by examples/repairability/evidence.py\nconst evidence = " + json.dumps(
        evidence, indent=2, ensure_ascii=False) + ";\n"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable evidence checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path, help="Output directory of a successful run.py invocation")
    args = parser.parse_args()
    if args.capture:
        capture(args.capture)
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == len(set(z.namelist()))
        data = {k: z.read(k) for k in z.namelist()}
    assert asset.read_text() == javascript(data)
    print("Checked 7 recorded claims and the interactive evidence.")
