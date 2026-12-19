"""Bill each provider proof, leaving the original case plans and first results intact."""
from argparse import ArgumentParser
from pathlib import Path

from inputs import E, HERE, check, components, identifier, read, write
from regression import implicit_names


def implementation(family):
    groups = components(family)
    if any(part in ("lag", "ticket") for part in groups):
        groups.append("shared")
    files = {}
    for group in groups:
        folder = HERE / "assisted" / group
        for f in sorted(folder.iterdir()):
            check(f.is_file() and not f.is_symlink() and f.suffix == ".lean" and f.stem not in files,
                  f"unexpected or duplicate assistance {f}")
            files[f.stem] = f.read_bytes()
    for part in components(family):
        check(part.title() + "Body" in files, f"missing provider {part}")
    return files


def write_case(original, outputs, c, plan):
    key = c["id"]
    target = outputs / key
    target.mkdir()
    paid = implementation(c["family"])
    classes = {}
    for name, level in plan.items():
        if c["groups"][name]["role"] == "body":
            check(name in paid, "missing charged body")
            continue
        check(name not in paid, f"unexpected replacement {name}")
        data = (original / key / (name+".lean")).read_bytes()
        if name == "Caller":
            data = implicit_names(data.decode()).encode()
        (target / (name+".lean")).write_bytes(data)
        classes[name] = level
    for name, data in paid.items():
        (target / (name+".lean")).write_bytes(data)
        classes[name] = "interactive"
    return classes


def prepare(work):
    frozen, attempt = work / "frozen", work / "attempt"
    original = E.attempt_keys(attempt)
    identity = {k: identifier(original[k]) for k in ("sources","groups","proofs")}
    check(E.same_json(identity, read(HERE/"initial.json")) and original["previous"] is None,
          "requires the original attempt")
    check(E.same_json(read(work/"first/inputs.json")["attempt"], original), "changed first evidence")
    cases = read(frozen/"sources/cases.json")["cases"]
    proofs = work / "assisted-proofs"
    proofs.mkdir()
    plan = read(attempt / "proofs/plan.json")
    current = {c["id"]: write_case(attempt/"proofs", proofs, c, plan[c["id"]]) for c in cases}
    write(proofs/"plan.json", current)
    dest = work / "assisted-plan"
    E.prepare(frozen, proofs, dest, after=work/"first")
    prepared = E.attempt_keys(dest)
    check(prepared["sources"] == original["sources"] and len(cases) == 39, "source or denominator drift")
    for all_groups in prepared["groups"].values():
        needed = {dep for g in all_groups.values() if g["role"] == "body" for dep in g["closure"]}
        for mod, g in all_groups.items():
            if g["role"] == "helper":
                check(mod in needed and g["level"] == "interactive", f"unused or unbilled helper {mod}")
            if g["role"] == "client":
                check(g["level"] == "contract" and all(
                    all_groups[m]["role"] in ("contract", "program") for m in g["closure"]),
                    "implementation visible to open caller")
    print("Charged 39 assisted plans", {k: identifier(prepared[k]) for k in identity})


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    prepare(parser.parse_args().work.resolve())
