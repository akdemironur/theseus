"""Materialize the unassisted v1 proof plan. Never read the results of a trial."""
from argparse import ArgumentParser
from pathlib import Path
from inputs import HERE, E, METHODS, check, components, identifier, imports, read, receipts, write


def claims(family, answer):
    bodies, premises, introductions, arguments = {}, [], [], []
    for part, var in zip(components(family), ("V", "W")):
        cls = part.title()
        law = part + "Provider"
        put, get = METHODS[part]
        bodies[cls+"Body"] = f"""import {cls}Model
import Library
import Theseus.Framework

namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem {law} {{p : Program}} (link : Header.Linked library p) :
    ∃ V : Class.Realization {cls}.shape, WithInt p (Class.table V) ∧
      Class.DefaultCtor p V ∧ Class.IntCall p V {cls}.{put} ∧ Class.Query p V {cls}.{get} := by
  cpp_verify using link

end Transfer
"""
        premises.append(f"    {{view{var} : Class.Realization {cls}.shape}}")
        arguments.append(f"""    (start{var} : Class.DefaultCtor program view{var})
    (act{var} : Class.IntCall program view{var} {cls}.{put})
    (test{var} : Class.Query program view{var} {cls}.{get})""")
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
    body_imports = "".join(f"import {mod}\n" for mod in bodies)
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
    return {**bodies, "Caller": caller, "Link": link, "Safety": safety, "Witness": witness}


def prepare(root):
    frozen = root / "frozen"
    check(E.same_json(receipts(frozen/"sources"), read(HERE / "selection.json")), "unrecognized selection")
    proofs = root / "proofs"
    proofs.mkdir()
    plans = {}
    for c in read(frozen/"sources/cases.json")["cases"]:
        plan = plans[c["id"]] = {}
        folder = proofs / c["id"]
        folder.mkdir()
        for mod, text in claims(c["family"], c["answer"]).items():
            (folder / (mod+".lean")).write_text(text)
            plan[mod] = "specifications" if mod.endswith("Body") else "contract" if mod == "Caller" else "interactive"
    write(proofs/"plan.json", plans)
    E.prepare(frozen, proofs, root/"attempt")
    data = read(root/"attempt/attempt.json")
    return {key: identifier(data[key]) for key in ("sources", "proofs", "groups")}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    actual = prepare(parser.parse_args().directory.resolve())
    check(E.same_json(actual, read(HERE / "initial.json")), "changed proof plan")
    print("Matched selection and initial attempts", actual)
