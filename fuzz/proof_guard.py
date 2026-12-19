"""Opt-in specialization of the Restore proof to a *symbolic* saved value.

The original modules are fixed to one translation unit, including its path.
Elaborate their proofs once per campaign with an abstract input in scope.
No fixture theorem applies to the resulting programs. Each client must
establish definitional equality with its actual fresh import.
"""

from pathlib import Path
import re
import subprocess

LOGIC = Path(__file__).resolve().parents[1] / "Theseus/Logic"
ORIGINAL = "tests/fixtures/logic/restore.cpp"


def source(n: int) -> str:
    if not 1 <= n <= 126 or n == 40:
        raise ValueError("generated saved value must be in 1..126 except the fixture value")
    return once((LOGIC.parents[1] / ORIGINAL).read_text(), "int x = 40;", f"int x = {n};")


def once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"Review changed guard proof site {old!r}")
    return text.replace(old, new)


def lean(name: str) -> str:
    return (LOGIC / f"{name}.lean").read_text().replace(ORIGINAL, "case.cpp")


def family() -> str:
    """Lift the imported shape and its checked proof scripts together."""
    shape = lean("Programs").split("def restore : Program :=\n")[1].split("\n\n")[0]
    shape = once(shape, '"case.cpp:19:13"⟩ 40', '"case.cpp:19:13"⟩ input.value')
    attempt = lean("GuardModel").split("def Attempt : Prop :=\n")[1].split("\n\n")[0]
    code = """import Theseus.Logic
import Theseus.Logic.GuardRules
import Theseus.Logic.Action
import Theseus.Logic.Link
import Theseus.Explore

namespace Theseus.Logic
class GuardInput where
  value : Int
  bounds : 1 ≤ value ∧ value ≤ 126

variable [input : GuardInput]
def guardProgram : Program :=
""" + shape + """

theorem guardBump : Bump guardProgram :=
  bump_body (file := "case.cpp") (id := "d0") rfl (by decide)

theorem guardFits : Fits input.value := by
  have h := input.bounds
  cpp_range

theorem guardLiteral : literal ⟨.int, .prvalue, "case.cpp:19:13"⟩ input.value = .num input.value := by
  change convert .int _ = _
  have z := arithmetic_int guardFits
  simp [arithmetic] at z
  split at z <;> simp_all

namespace Guard
def GeneratedAttempt : Prop :=
""" + attempt.replace("restore", "guardProgram") + """
end Guard
end Theseus.Logic

"""
    modules = ("GuardSpec", "RestoreMain", "RestoreClient", "GuardLifecycle",
               "GuardBorrow", "GuardExit", "Guard", "GuardFrames", "GuardIris",
               "GuardLink", "GuardActions", "RestoreVerified")
    for mod in modules:
        script = re.sub(r"^import .*\n", "", lean(mod), flags=re.M)
        script = re.sub(r"\brestore\b", "guardProgram", script)
        script = re.sub(r"\bAttempt\b", "GeneratedAttempt", script)
        script = script.replace("restore_bump", "guardBump")
        if mod.startswith("Restore"):
            # Four derived constants in the original closed caller. In this
            # version every intermediate addition has a symbolic range proof.
            values = {"40": "input.value", "41": "(input.value+1)",
                      "79": "(input.value+(input.value+1)-2)",
                      "83": "(input.value+(input.value+1)+2)"}
            script = re.sub(r"\b(40|41|79|83)\b", lambda m: values[m[0]], script)
            script = script.replace("have n : Fits input.value := by unfold Fits; decide",
                                    "have n := guardFits")
            script = script.replace("handler_available n (by decide)",
                                    "handler_available n (by cpp_range)")
            script = script.replace("by cpp_range", "by have h := input.bounds; cpp_range")
        if mod == "RestoreMain":
            # Explicitly check the final silent handler epilogue. Inferring the
            # intermediate post-release memory from a symbolic catch value
            # incurs excessive reduction in endCaught/jumpScope.
            script = once(script,
                          "exact chain (endCaught rfl) (chain (jumpScope rfl) (mainReturn rfl))",
                          "guard_block")
            script = once(script, "(declLit (out := afterX) rfl rfl) (chain Arguments.seq ?_)",
                          "(declLit (out := afterX) rfl ?_) (chain Arguments.seq ?_)\n"
                          '  · rw [show literal (pos "19:13") input.value = .num input.value from guardLiteral]; rfl')
        code += f"\nsection -- {mod}\n"
        if mod not in ("GuardFrames", "GuardIris"):
            code += "variable [input : Theseus.Logic.GuardInput]\n"
        code += script
        code += "\nend\n" * (1 + script.count("noncomputable section"))
    return code + "\n" + Path(__file__).with_name("GuardCut.lean").read_text()


def prepare(workdir: Path, root: Path = LOGIC.parents[1]) -> None:
    workdir = workdir.resolve()
    workdir.mkdir(parents=True, exist_ok=True)
    path = workdir / "GuardFamily.lean"
    path.write_text(family())
    subprocess.run(["lake", "env", "lean", "-j2", "-M4096", "-R", workdir, "-o", path.with_suffix(".olean"),
                    path], check=True, cwd=root)


def proof(n: int) -> str:
    caught = 2 * n - 1
    normal = 2 * n + 3
    # Reuse only the generic one-fork construction, independently of every
    # verification proof and fixture-specific existence theorem.
    fork = lean("Witnesses").split("namespace Theseus.Logic\n")[1].split("/-- A model-only")[0]
    return f"""
def Domain (x : Int) : Prop := 1 ≤ x ∧ x ≤ 126 ∧ x ≠ 40

theorem admissible : Domain {n} := by unfold Domain; decide

theorem inhabited : ∃ x, Domain x := ⟨_, admissible⟩

local instance input : GuardInput := ⟨{n}, admissible.1, admissible.2.1⟩

theorem imported_guard : program = guardProgram := rfl

theorem caller (spec : GuardContract program) :
    VerifiedMain program (fun z => z = {caught} ∨ z = {normal}) (fun _ => False) := by
  rw [imported_guard] at spec ⊢
  exact restore_client spec

theorem implementation : GuardContract program := by
  rw [imported_guard]
  exact Guard.attempt_verified

theorem verified :
    VerifiedMain program (fun z => z = {caught} ∨ z = {normal}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal z) => z = {caught} ∨ z = {normal}
    | .final (.terminated _) | .final (.fault _) => False := by
  cases s with
  | live => exact adequacy verified _ path
  | final o => cases o <;> exact adequacy verified _ path

theorem observed {{w : Word}} {{o : Outcome}}
    (walk : RollbackTrace.Walk program .all (initial program) w (.final o)) :
    w = [Guard.event] ∧ GuardCut program {n} (initial program) o := by
  rw [imported_guard] at walk ⊢
  have eq := restore_exactly_once walk
  subst w
  exact ⟨rfl, guardCut walk⟩

{fork}
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem witness : OutcomeOf program (.normal {caught}) :=
  initial_sound (fuel := 250) (normal_eq (by decide +kernel))

theorem witness2 : OutcomeOf program (.normal {normal}) :=
  viaFork_sound (index := 3) (n := 250) (normal_eq (by decide +kernel))
"""


def controls(n: int) -> dict[str, str]:
    return {"omitted_outcome": f"""
theorem omitted_outcome : ¬ VerifiedMain program (· = {2*n - 1}) (fun _ => False) := by
  intro proposed
  have wrong := proposed.outcome witness2
  change ({2*n + 3} : Int) = {2*n - 1} at wrong
  exact (by decide : ({2*n + 3} : Int) ≠ {2*n - 1}) wrong
"""}
