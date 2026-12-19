"""Rebuild the second proof archive with the three published helper corrections."""
from argparse import ArgumentParser
from pathlib import Path
import shutil

import attempt
from inputs import HERE, E, check, read

# Names deprecated under warnings-as-errors, plus an ambiguous condition
# exposed by elaborating the previously blocked DynamicRecord module.
REPAIRS = {
    "ArrayObserve": [("if_pos h", "ite_eq_left h", 1), ("if_neg h", "ite_eq_right h", 1)],
    "DynamicBranch": [("if_pos eq", "ite_eq_left eq", 2), ("if_neg eq", "ite_eq_right eq", 2)],
    "DynamicRecord": [("ite_eq_left rfl,stage",
                       "ite_eq_left (show (none : Model).isNone = true from rfl),stage", 1)],
}


def correct(name, data):
    for before, after, count in REPAIRS.get(name, []):
        check(data.count(before.encode()) == count, f"unexpected repair site {name}")
        data = data.replace(before.encode(), after.encode())
    return data


def modules(family):
    files = attempt.modules(family, HERE / "providers")
    return {name: correct(name, data) for name, data in files.items()}


def prepare(root):
    original = E.attempt_keys(root / "attempt")
    check(original["previous"] is None and E.same_json(attempt.identity(original), read(HERE/"initial.json")),
          "expected the second original attempt")
    check(E.same_json(read(root/"first/inputs.json")["attempt"], original), "different first attempt")
    cases = read(root/"frozen/sources/cases.json")["cases"]
    proofs = root / "assisted-proofs"
    shutil.copytree(root/"attempt/proofs", proofs)
    providers = root / "assisted-providers"
    shutil.copytree(HERE/"providers", providers)
    for file in providers.rglob("*.lean"):
        file.write_bytes(correct(file.stem, file.read_bytes()))
    for c in cases:
        for mod, data in modules(c["family"]).items():
            path = proofs / c["id"] / (mod + ".lean")
            check(correct(mod, path.read_bytes()) == data, "original provider bytes")
            path.write_bytes(data)
    dest = root / "assisted-attempt"
    E.prepare(root/"frozen", proofs, dest, after=root/"first")
    prepared = E.attempt_keys(dest)
    attempt.validate(cases, prepared)
    check(E.same_json(prepared["groups"], original["groups"]) and prepared["sources"] == original["sources"],
          "changed declaration, import, class or source")
    return attempt.identity(prepared)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    hashes = prepare(args.directory.resolve())
    check(E.same_json(hashes, read(HERE/"assisted.json")), "changed assisted plan")
    print("Matched second assisted plan", hashes)
