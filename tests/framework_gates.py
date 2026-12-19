"""Two live owner tables. Check both ways to bypass a destructive call."""
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fuzz"))
sys.path.insert(0, str(ROOT / "scripts"))
import automatic_owner as owner
from framework_measure import explicit_invocation
from proof_campaign import check_axioms, checked, lean, screen, translate


class Pop(owner.GatedPop):
    def spec(self):
        return dict(allowed=[39], inventory=[("acquire", 0), ("acquire", 1),
                                             ("release", 0), ("release", 1)])


class Move(owner.GatedMove):
    def spec(self):
        return dict(allowed=[27], inventory=[("acquire", 0), ("release", 0)])


def verify(model, name, header):
    answer, = model.spec()["allowed"]
    lists = isinstance(model, Pop)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / header).parent.mkdir(parents=True)
        shutil.copy2(ROOT / header, work / header)
        shutil.copy2(ROOT / "tests/framework" / name, work / "case.cpp")
        program = translate(work, False, ["--link", header, "--declarations"])
        client = owner.open_claim(answer, None, lists)
        if not explicit_invocation(client, "client", "client"):
            raise ValueError("expected cpp_client alone")
        rules = ["Right.short", "Right.more"]
        if lists:
            rules.append("Expression.negate")
        checks = owner.audit(model, answer, None, rules)
        for mod, text in [("Program", program), ("Open", client),
                          ("Link", owner.linkage(answer, None, lists)),
                          ("Witness", owner.record_proof(model, answer)), ("Checks", checks)]:
            if mod != "Checks":
                screen(text)
            result = lean(ROOT, work, mod, text, owner.SUPPORT)
            if result.returncode:
                raise ValueError(result.stdout[:1300])
        if check_axioms(checks, result.stdout, "Campaign") != 4:
            raise ValueError("missing axiom checks")
        wrong = 76 if lists else 3
        bad = lean(ROOT, work, "Wrong", owner.open_claim(wrong, None, lists), owner.SUPPORT)
        if bad.returncode == 0 or not all(x in bad.stdout for x in ("case.cpp:", "unsolved goals")):
            raise ValueError(bad.stdout[:600])
        print(name, "open caller, link, outcome, allocation order and wrong answer checked")


def reduced():
    model = owner.GatedPop(3, 0, 0)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        header = owner.LIST_HEADER
        (work / header).parent.mkdir(parents=True)
        shutil.copy2(ROOT / header, work / header)
        (work / "case.cpp").write_text(model.source())
        result = checked(os.environ["THESEUS"], "--all", "--coalesce", "--nodes", "100000000",
                         "--fuel", "2000", "--link", header, "case.cpp", cwd=work)
        if result.splitlines() != ["complete", "ok 0"]:
            raise ValueError(result)
        print("two traversals with reuse and equal payloads reached exactly 0")


if __name__ == "__main__":
    os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
    reduced()
    verify(Move(0, 19, 0), "guarded_move.cpp", owner.HEADER)
    verify(Pop(0, 13, 0), "guarded_pop.cpp", owner.LIST_HEADER)
