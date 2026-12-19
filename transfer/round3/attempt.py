"""Charge the full interactive providers. Callers see only public contracts."""
from argparse import ArgumentParser
from pathlib import Path
from inputs import HERE, E, METHODS, check, components, identifier, imports, read, receipts, write


SHARED = HERE.parent / "round1/assisted/shared"


def modules(family, providers):
    groups = [providers / part for part in components(family)]
    if family != "array":
        groups.append(SHARED)
    files = {}
    for folder in groups:
        check(folder.is_dir() and not folder.is_symlink(), "indirect or missing provider group")
        for file in sorted(folder.iterdir()):
            check(file.is_file() and not file.is_symlink() and file.suffix == ".lean"
                  and file.stem not in files, f"unexpected provider file {file}")
            if family == "dynamic" and folder == SHARED and file.stem == "TicketObserve":
                continue
            files[file.stem] = file.read_bytes()
    return files


def application(family, answer):
    claims, premises, introductions, arguments = [], [], [], []
    for part, var in zip(components(family), ("V", "W")):
        cls = part.title()
        law = part + "Provider"
        put, get = METHODS[part]
        claims.append(cls+"Body")
        premises.append(f"    {{view{var} : Class.Realization {cls}.shape}}")
        arguments.append(f"""    (start{var} : Class.DefaultCtor program view{var})
    (_act{var} : Class.IntCall program view{var} {cls}.{put})
    (_test{var} : Class.Query program view{var} {cls}.{get})""")
        introductions.append(f"  obtain ⟨view{var},book{var},start{var},act{var},test{var}⟩ := {law} header")
    if family == "paired":
        premises.append("    (book : Together program (Class.table viewV) (Class.table viewW))")
        application = "caller ⟨bookV.destroy,bookW.destroy⟩ startV actV testV startW actW testW"
    else:
        premises.append("    (book : WithInt program (Class.table viewV))")
        application = "caller bookV startV actV testV"
    binders = "\n".join(premises + arguments)
    caller = f"""{imports(family)}import Program

namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem caller
{binders} :
    Complete program {answer} := by
  cpp_client

end Transfer
"""
    intro = "\n".join(introductions)
    body_imports = "".join(f"import {mod}\n" for mod in claims)
    link = f"""{body_imports}import Caller

namespace Transfer
open Theseus Theseus.Logic Theseus.Framework.Automatic

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) := by
{intro}
  exact ({application}).verified

end Transfer
"""
    safety = f"""import Link
import Theseus.Logic.Normal

namespace Transfer
open Theseus Theseus.Logic

theorem safe : NormalResult program {answer} := verified.normal

end Transfer
"""
    witness = f"""import Program
import Theseus.Library.Execution

namespace Transfer
open Theseus

set_option maxRecDepth 32768 in
theorem reachable : OutcomeOf program (.normal {answer}) :=
  initial_sound (Library.Execution.completed 2000 (by decide +kernel))

end Transfer
"""
    return {"Caller": caller, "Link": link, "Safety": safety, "Witness": witness}


def identity(data):
    return {key: identifier(data[key]) for key in ("sources", "proofs", "groups")}


def validate(cases, data):
    for case in cases:
        cid, family = case["id"], case["family"]
        groups = data["groups"][cid]
        public = {p.title()+"Model" for p in components(family)}
        bodies = {p.title()+"Body" for p in components(family)}
        dependencies = {d for name in bodies for d in groups[name]["closure"]}
        check(set(groups["Caller"]["closure"]) == public | {"Program"}
              and groups["Caller"]["level"] == "contract", f"implementation in caller {cid}")
        check(set(groups["Wrong"]["closure"]) == public | {"Program"}, f"bad control {cid}")
        check(set(groups["Link"]["imports"]) == bodies | {"Caller"}, f"missing provider in {cid}")
        for name, group in groups.items():
            if group["role"] in {"helper", "body"}:
                check(name in (dependencies | bodies) and group["level"] == "interactive",
                      f"unused or unbilled provider {cid}/{name}")


def prepare(root, *, assisted=False):
    frozen = root / "frozen"
    check(E.same_json(receipts(frozen/"sources"), read(HERE / "selection.json")), "selection drift")
    cases = read(frozen/"sources/cases.json")["cases"]
    prefix = "assisted-" if assisted else ""
    providers = HERE / (prefix + "providers")
    proofs = root / (prefix + "proofs")
    proofs.mkdir()
    plans = {}
    for c in cases:
        cid, family = c["id"], c["family"]
        plan = plans[cid] = {}
        folder = proofs / cid
        folder.mkdir()
        for name, source in application(family, c["answer"]).items():
            (folder / (name+".lean")).write_text(source)
            plan[name] = "contract" if name == "Caller" else "interactive"
        for name, content in modules(family, providers).items():
            check(name not in plan, f"provider shadows {name}")
            (folder / (name+".lean")).write_bytes(content)
            plan[name] = "interactive"
    write(proofs/"plan.json", plans)
    archive = root / (prefix + "attempt")
    E.prepare(frozen, proofs, archive, after=root/"first" if assisted else None)
    saved = read(archive/"attempt.json")
    validate(cases, saved)
    return identity(saved)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    actual = prepare(args.directory.resolve())
    check(E.same_json(actual, read(HERE / "initial.json")), "changed proof plan")
    print("Matched selection and initial attempts", actual)
