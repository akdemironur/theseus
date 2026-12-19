"""Replay paired early returns at the public caller boundary. No provider or case credit."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import framework_evaluate as E
from framework_measure import check, digest, read, write
from streams import Draw, render


# Frozen draw literals, result, line and column of the reachable return.
CASES = {"PairedStream27": ([1, 1, 2, 4, 24], 5, "12:60"),
         "PairedStream28": ([1, 1, 0, 12, 26], 4, "12:36"),
         "PairedStream30": ([0, 0, 0, 0, 0], 1, "8:33")}
# Same three feature axes. Use the smallest nonnegative payload with
# the same promotion. PairedStream30 is already the all-zero edge.
SMALL = {"PairedStream27": ([1, 1, 2, 4, 0], "9:58"),
         "PairedStream28": ([1, 1, 0, 3, 0], "9:33")}
UNITS = ("Program", "ArrayModel", "LifetimeModel", "Caller", "Wrong")


def identify(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def require_equal(actual, expected, label):
    check(E.same_json(actual, expected), f"changed {label}")


def inventory(folder, expected):
    check(folder.is_dir() and not folder.is_symlink(), f"indirect folder {folder}")
    require_equal(sorted(p.name for p in folder.iterdir()), sorted(expected), str(folder))


def minimum(draw, answer):
    # Keep both receivers, their declaration order, one nonzero promotion,
    # both distinct observations and the taken branch. No funding is needed.
    layout, boundary, _, value, _ = draw
    check(boundary in (0, 1) and answer == 1 + value % 9, "not an unfunded promotion")
    objects = ["Deposit d;", "BandLatch a;"]
    first, second = objects[::-1] if layout else objects
    return f"""#include "pricing.hpp"
int main() {{
  {first}
  {second}
  a.submit({answer});
  if (d.unfunded()) return a.current();
}}
"""


def diagnosis(mod, result, out, loc, value, repaired):
    caller = mod == "Caller"
    if repaired:
        status = "pass" if caller else "matched control"
    else:
        status = "unresolved obligation" if caller else "unexpected control outcome"
    require_equal([result["status"], result["residuals"]], [status, int(caller != repaired)], mod)
    if status == "pass":
        return
    check(result["stage"] == "proof", "non-proof failure")
    text = (out / "proof.log").read_text()
    equality = f"{value} = {value + 1}"
    goal = f"case «{loc}»"
    errors = re.findall(r"error(?:\([^)]*\))?: (.*)", text)
    expect = "unsolved goals" if caller or repaired else "'change' tactic failed, pattern"
    require_equal(errors, [expect], "proof errors")
    if repaired:
        check(goal in text and f"⊢ {equality}\n" in text, "wrong rejection")
    else:
        marker = f'atLoc := "{loc}" }} "_ZNK9BandLatch7currentEv"'
        check(text.count(marker) == 1, "wrong observer")
        if caller:
            check(goal in text and "⊢ Local book.provider.ledger program" in text, "wrong caller goal")
        else:
            check(f"pattern\n  {equality}\nis not definitionally equal to target\n"
                  "  Framework.Automatic.Local resources.provider.ledger program" in text,
                  "wrong control failure")


def replay(attempt, folder, producing, repaired, *, src=None, engine=None):
    src = src or E.ROOT
    engine = engine or E.engine()
    check(not producing or (src == E.ROOT and engine == E.engine()), "wrong build")
    check(not attempt.is_symlink() and not folder.is_symlink(), "indirect replay")
    data = E.attempt_keys(attempt)
    require_equal({k: identify(data[k]) for k in ("sources", "proofs", "groups")},
                  read(src / "transfer/round2/initial.json"), "initial inputs")
    cases = read(attempt / "sources/cases.json")["cases"]
    text = (src / "tests/LogicDependencies.lean").read_text()
    traversal = text[text.index("private def dependencies"):text.index("/-- Coverage follows")]
    if producing:
        folder.mkdir()
    env = E.environment() if producing else None
    results = {}
    for kind in ("original", "typed", "reduced"):
        base = folder / kind
        archive = base / "archive"
        results[kind] = {}
        for key, (draw, answer, point) in CASES.items():
            if kind == "typed" and key not in SMALL:
                check(not any(draw), "omitted a reducible case")
                continue
            c, = [row for row in cases if row["id"] == key]
            source = attempt / "sources" / key
            filename = key + ".cpp"
            require_equal([c["family"], c["answer"], c["program"][2]], ["paired", answer, filename], "case")
            predicted = read(source / "prediction.json")
            require_equal([predicted["selection"]["draw"], predicted["allowed"], predicted["eligible"],
                           predicted["committed"]], [draw, [answer], True, []], "input")
            proofs, sources = (archive / name / key for name in ("proofs", "sources"))
            if producing:
                proofs.mkdir(parents=True)
                sources.mkdir(parents=True)
                (base / key).mkdir()
            cpp = (source / filename).read_bytes()
            require_equal(render("paired", Draw(*draw)), cpp.decode(), "source replay")
            if kind == "typed":
                smaller, point = SMALL[key]
                check(smaller[:3] == draw[:3] and sum(smaller) < sum(draw)
                      and smaller[3:] == [answer - 1, 0], "wrong typed minimum")
                draw = smaller
                cpp = render("paired", Draw(*draw)).encode()
            if kind == "reduced":
                point = "6:28"
                cpp = minimum(draw, answer).encode()
            local = filename + ":" + point
            E.save_or_check(sources / filename, cpp, producing)
            shared = ("pricing.hpp", "band_latch.hpp", "deposit.hpp", "ArrayModel.lean",
                      "LifetimeModel.lean", "Wrong.lean")
            for name in shared:
                E.save_or_check(sources / name, (source / name).read_bytes(), producing)
            E.save_or_check(proofs / "Caller.lean", (attempt / "proofs" / key / "Caller.lean").read_bytes(), producing)
            inventory(sources, [filename, *shared])
            inventory(proofs, ["Caller.lean"])
            case = dict(c, groups={m: g for m, g in c["groups"].items() if m in UNITS})
            groups = E.proof_files(archive, case, {"Caller": "contract"})
            require_equal(sorted(groups), sorted(["Library", *UNITS]), "unit inventory")
            require_equal(groups, {m: data["groups"][key][m] for m in groups}, "caller boundary")
            info = dict(attempt=dict(groups={key: groups}), traversal=traversal)
            statuses = {}
            for mod in UNITS:
                out = base / key / mod
                item = E.unit(out, mod, groups[mod], case, info, [], env)
                check(not out.is_symlink() and item["stages"], "missing proof group")
                if mod in ("Caller", "Wrong"):
                    diagnosis(mod, item, out, local, answer, repaired)
                else:
                    check(item["status"] == "pass", f"failed prerequisite {key}/{mod}")
                code = int(item["status"] != "pass")
                require_equal([[s["returncode"], s["timeout"]] for s in item["stages"]],
                              [[0, False]] * (len(item["stages"]) - 1) + [[code, False]], "stage exits")
                statuses[mod] = [item["status"], digest(out / "stages.json")]
            inventory(base / key, UNITS)
            results[kind][key] = dict(draw=draw, answer=answer, loc=local, units=statuses,
                                      source=digest(sources / filename))
            if producing:
                print(kind, key, statuses["Caller"][0], statuses["Wrong"][0], flush=True)
        inventory(base, ["archive", *results[kind]])
        inventory(archive, ["sources", "proofs"])
        for name in ("sources", "proofs"):
            inventory(archive / name, results[kind])
    summary = dict(repaired=repaired, engine=identify(engine), results=results)
    if producing:
        write(folder / "summary.json", summary)
    inventory(folder, ["summary.json", *results])
    require_equal(read(folder / "summary.json"), summary, "summary")
    return summary


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "check"))
    parser.add_argument("attempt", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--repaired", action="store_true")
    args = parser.parse_args()
    replay(args.attempt.resolve(), args.output.resolve(), args.action == "run", args.repaired)
    print("Checked three original paired callers, two typed reductions and three source minima")
