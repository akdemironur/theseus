"""Materialize the exact second selection. This does not import or prove any case."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re
import shutil
import sys

from streams import ROOT, HERE, FAMILIES, Draw, render
import predictions

sys.path.insert(0, str(ROOT / "scripts"))
import framework_evaluate as E
from framework_measure import read, write, check, digest


HEADERS = dict(array="band_latch.hpp", dynamic="dynamic.hpp", lifetime="deposit.hpp", paired="pricing.hpp")
METHODS = dict(array=("submit", "current"), dynamic=("record", "waiting"), lifetime=("submit", "unfunded"))
FIXED = [(f, f"{f}_{arm}.cpp") for f in FAMILIES[:3] for arm in "ab"] + [("paired", "quote.cpp")]
AUTO = "Framework.Automatic."
CLASS = AUTO + "Class."


def components(family):
    return ["array", "lifetime"] if family == "paired" else [family]


def pattern(source):
    # Only a diversity statistic. Preserve every argument and result for checking.
    body = source.split("int main()", 1)[1]
    ids = {}
    for key in re.findall(r"\b(?:BandLatch|Echo|Deposit|int)\s+(\w+)", body):
        ids.setdefault(key, f"var{len(ids)}")
    for var, name in ids.items():
        body = re.sub(r"\b" + var + r"\b", name, body)
    return re.sub(r"\b[0-9]+\b", "#", " ".join(body.split()))


def provider(family):
    cls = family.title()
    put, get = METHODS[family]
    return (f"∀ {{p : Program}}, Header.Linked library p → ∃ V : {CLASS}Realization {cls}.shape, "
            f"{AUTO}WithInt p ({CLASS}table V) ∧ {CLASS}DefaultCtor p V ∧ "
            f"{CLASS}IntCall p V {cls}.{put} ∧ {CLASS}Query p V {cls}.{get}")


def caller(family, result):
    models, premises = [], []
    for key, var in zip(components(family), ["V", "W"]):
        cls = key.title()
        put, get = METHODS[key]
        models.append(f"{{{var} : {CLASS}Realization {cls}.shape}}")
        premises += [f"{CLASS}DefaultCtor program {var}", f"{CLASS}IntCall program {var} {cls}.{put}",
                     f"{CLASS}Query program {var} {cls}.{get}"]
    ledger = (f"{AUTO}Together program ({CLASS}table V) ({CLASS}table W)" if family == "paired"
              else f"{AUTO}WithInt program ({CLASS}table V)")
    return "∀ " + " ".join(models) + ", " + " → ".join(
        [ledger, *premises, f"{AUTO}Complete program {result}"])


def imports(family):
    return "".join(f"import {part.title()}Model\n" for part in components(family))


def control(family, answer):
    # Additional explicit change is confined to this negative test.
    return f"""{imports(family)}import Program

namespace Transfer
open Theseus

example : {caller(family, answer+1)} := by
  intro {'V W resources lc lp lq tc tp tq' if family == 'paired' else 'V resources construct push observe'}
  cpp_client
  change ({answer} : Int) = {answer+1}
end Transfer
"""


def selected():
    for family, source in FIXED:
        key = family.title() + ("Fixed" if family == "paired" else source[-5].upper())
        yield family, key, source, (HERE/family/source).read_text(), predictions.standalone(family, source), None
    for i, row in enumerate(read(HERE / "draws.json")):
        family = row["family"]
        draw = Draw(*row["draw"])
        key = family.title() + f"Stream{i:02}"
        yield family, key, f"{key}.cpp", render(family, draw), predictions.generated(family, draw), row


def model(family, part):
    text = (HERE/part/"Contract.lean").read_text()
    if family == "paired" and part == "array":
        return "import Theseus.Framework.Automatic.Together\n" + text
    return text


def materialize(folder):
    folder.mkdir()
    cases = []
    for family, key, source, cpp, spec, row in selected():
        work = folder / key
        work.mkdir()
        answer, = spec["allowed"]
        check(type(answer) is int and 0 <= answer < 239, "outside native return range")
        (work / source).write_text(cpp)
        write(work / "prediction.json", dict(**spec, selection=row, eligible=True))
        for part in set([family] + components(family)):
            for name in ("spec.md", "oracle.py", HEADERS[part]):
                shutil.copyfile(HERE / part / name, work / (name if name.endswith(".hpp") else part+"-"+name))
        for name in ("streams.py", "predictions.py"):
            shutil.copyfile(HERE / name, work / name)
        shutil.copyfile(ROOT/"fuzz/examples/transfer2.rs", work/"transfer2.rs")
        (work/"Wrong.lean").write_text(control(family, answer))
        groups = {}
        for part in components(family):
            prefix = part.title()
            (work/(prefix+"Model.lean")).write_text(model(family, part))
            groups[prefix+"Model"] = dict(role="contract")
            groups[prefix+"Body"] = dict(role="body", name=part+"Provider", type=provider(part),
                                        requires=["Theseus." + CLASS + method
                                                  for method in ("DefaultCtor", "IntCall", "Query")])
        laws = ["Class.DefaultCtor.start", "Class.IntCall.invoke", "Class.Query.inspect",
                "Table.Introduction.liftWith", "Table.Operation.liftWith"]
        laws += ["Together.provider", "Table.Destructor.sum"] if family == "paired" else ["WithInt.provider"]
        require = ["Theseus." + AUTO + law for law in laws]
        require += [f"Transfer.{part.title()}.{op}" for part in components(family) for op in METHODS[part]]
        groups.update(Caller=dict(role="client", name="caller", judgment="complete",
                                  type=caller(family, answer), requires=require),
                      Wrong=dict(role="control", expect=[f"case «{source}:", f"{answer} = {answer+1}"]),
                      Link=dict(role="link", name="verified"), Safety=dict(role="safety", name="safe"),
                      Witness=dict(role="witness", name="reachable"))
        cases.append(dict(id=key, family=family, answer=answer, namespace="Transfer",
                          shape=pattern(cpp), source="self-authored after 38f8f9b, " +
                          (row["point"] if row else "independent fixed caller"),
                          header=["Library", "library", HEADERS[family]], program=["Program", "program", source],
                          spec=family+"-spec.md", oracle="prediction.json", groups=groups))
    check(len(cases) == 39 and len({c["id"] for c in cases}) == 39, "selection changed")
    write(folder / "cases.json", dict(round="v2-initial", cases=cases))


def identifier(obj):
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def receipts(source):
    hashes = E.manifest(source)
    cases = read(source / "cases.json")["cases"]
    rows = []
    for c in cases:
        key = c["id"]
        files = {name: record for name, record in hashes.items() if name.startswith(key + "/")}
        rows.append(dict(id=key, family=c["family"], files=identifier(files),
                         source=digest(source/key/c["program"][2]), shape=identifier(c["shape"]),
                         answer=c["answer"], declarations=identifier(c["groups"])))
    return dict(round="v2-initial", frozen_files=identifier(hashes), files=len(hashes), cases=rows,
                unique_sources=len({r["source"] for r in rows}), shapes=len({r["shape"] for r in rows}))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    base = args.directory.resolve()
    base.mkdir(exist_ok=True)
    materialize(base / "source")
    receipt = receipts(base / "source")
    check(E.same_json(receipt, read(HERE / "selection.json")), "changed transfer inputs")
    E.freeze(base / "source", base / "frozen")
    print("Frozen", len(receipt["cases"]), "selected cases", receipt["frozen_files"])
